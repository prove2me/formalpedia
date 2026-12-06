-- Prove2me | solution 1 for Kyprianou.Ch09.levyNegativeTailPropagationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:49:11.874608+00:00
-- url     : https://prove2.me/submissions/21333c28-8997-406b-8595-148379713abc

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : LevyFoundations.IsLevyProcess X P) (t : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (h : 0 < P {ω | X t ω < -ε}) :
    ∀ a : ℝ, ∃ s : ℝ≥0, 0 < P {ω | X s ω < a} := by
  let u := fun n : ℕ => (n : ℝ≥0) * t
  have hu (n : ℕ) : u (n + 1) = u n + t := by
    simp [u, Nat.cast_succ, add_mul]
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by simp [hX.start_zero]
  have hr (n : ℕ) : 0 < P {ω | X (u (n + 1)) ω < -((n + 1 : ℕ) : ℝ) * ε} := by
    induction n with
    | zero =>
      simpa [u, neg_mul] using h
    | succ n ih =>
      let s := u (n + 1)
      let r := u (n + 1 + 1)
      have hsr : r = s + t := hu (n + 1)
      have hs : s ≤ r := by rw [hsr]; exact le_add_of_nonneg_right zero_le
      have hI := hX.indep_increments.indepFun_eval_sub (zero_le (a := s)) hs h0
      have hstat :
          P {ω | X r ω - X s ω < -ε} = P {ω | X t ω < -ε} := by
        rw [hsr]
        have hD := (hX.stationary_increments s t).measure_mem_eq (measurableSet_Iio (a := -ε))
        change P {ω | X (s + t) ω - X s ω < -ε} =
          P {ω | X t ω - X 0 ω < -ε} at hD
        simpa only [hX.start_zero, sub_zero] using hD
      have hE : P ({ω | X s ω < -((n + 1 : ℕ) : ℝ) * ε} ∩
          {ω | X r ω - X s ω < -ε}) =
          P {ω | X s ω < -((n + 1 : ℕ) : ℝ) * ε} * P {ω | X r ω - X s ω < -ε} :=
        hI.measure_inter_preimage_eq_mul _ _ measurableSet_Iio measurableSet_Iio
      have hpos : 0 < P ({ω | X s ω < -((n + 1 : ℕ) : ℝ) * ε} ∩
          {ω | X r ω - X s ω < -ε}) := by
        rw [hE, hstat]
        exact pos_iff_ne_zero.mpr (mul_ne_zero ih.ne' h.ne')
      refine hpos.trans_le (measure_mono ?_)
      intro ω hω
      have h1 : X s ω < -((n + 1 : ℕ) : ℝ) * ε := hω.1
      have h2 : X r ω - X s ω < -ε := hω.2
      change X r ω < -((n + 1 + 1 : ℕ) : ℝ) * ε
      push_cast at h1 ⊢
      nlinarith only [h1, h2]
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt (-a / ε)
  have hm : -((n + 1 : ℕ) : ℝ) * ε < a := by
    have h1 : -a < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    push_cast
    linarith
  exact ⟨u (n + 1), (hr n).trans_le (measure_mono (fun _ hw => lt_trans hw hm))⟩
