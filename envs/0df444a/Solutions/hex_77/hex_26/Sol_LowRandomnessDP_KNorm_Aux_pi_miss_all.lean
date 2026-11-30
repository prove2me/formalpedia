-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.pi_miss_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:21.4791+00:00
-- url     : https://prove2.me/submissions/3f53cb40-331f-43ae-9f6e-2bc3ae0f9833

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

theorem solution {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (s : ℕ) (q : ℝ) (hq : 0 ≤ q) (hμA : ENNReal.ofReal q ≤ μ A) :
    Measure.pi (fun _ : Fin s => μ) {ω | ∀ i, ω i ∉ A} ≤
      ENNReal.ofReal (Real.exp (-(s * q))) := by
  have hset : {ω : Fin s → α | ∀ i, ω i ∉ A} = Set.pi Set.univ (fun _ => Aᶜ) := by
    ext ω; simp
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prob_compl_eq_one_sub hA]
  have h1 : 1 - μ A ≤ ENNReal.ofReal (Real.exp (-q)) := by
    calc 1 - μ A ≤ 1 - ENNReal.ofReal q := tsub_le_tsub_left hμA _
      _ = ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq]
      _ ≤ ENNReal.ofReal (Real.exp (-q)) := by
          apply ENNReal.ofReal_le_ofReal
          linarith [Real.add_one_le_exp (-q)]
  calc (1 - μ A) ^ s ≤ (ENNReal.ofReal (Real.exp (-q))) ^ s := pow_le_pow_left₀ (by positivity) h1 s
    _ = ENNReal.ofReal (Real.exp (-(s * q))) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; ring
