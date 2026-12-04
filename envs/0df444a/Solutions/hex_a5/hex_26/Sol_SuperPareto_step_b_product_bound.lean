-- Prove2me | solution 1 for SuperPareto.step_b_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T15:25:02.336211+00:00
-- url     : https://prove2.me/submissions/aa60d646-a6cc-4c30-9e50-77c501bcc76e

import Mathlib
import Definitions.hex_86.hex_01.Def_SuperPareto_IsWNA

open MeasureTheory Filter Topology
open scoped BigOperators

namespace SuperPareto

end SuperPareto

open SuperPareto

theorem solution {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hWNA : IsWNA P X) (k : ι) (θ : ι → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (t δ : ℝ) :
    P.real {ω | t ≤ ∑ i ∈ Finset.univ.erase k, θ i * X i ω} * P.real {ω | X k ω < δ} ≤
      P.real {ω | t ≤ ∑ i ∈ Finset.univ.erase k, θ i * X i ω ∧ X k ω < δ} := by
  let J := {j : ι // j ≠ k}
  let vec : Ω → J → ℝ := fun ω j => X j.1 ω
  let S : Set (J → ℝ) := {y | ∑ j : J, θ j.1 * y j < t}
  let A : Set Ω := {ω | t ≤ ∑ i ∈ Finset.univ.erase k, θ i * X i ω}
  let L : Set Ω := {ω | vec ω ∈ S}
  let C : ℕ → Set Ω := fun m => {ω | X k ω ≤ δ - 1 / ((m : ℝ) + 1)}
  let B : Set Ω := {ω | X k ω < δ}

  have hsum (ω : Ω) :
      (∑ i ∈ Finset.univ.erase k, θ i * X i ω) = ∑ j : J, θ j.1 * X j.1 ω := by
    simpa using (Finset.sum_subtype (Finset.univ.erase k) (by intro i; simp) (fun i => θ i * X i ω))

  have hLcompl : L = Aᶜ := by
    ext ω
    simp only [L, S, vec, A, Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [← hsum ω]
    exact (lt_iff_not_ge : ((∑ i ∈ Finset.univ.erase k, θ i * X i ω) < t) ↔
      ¬ t ≤ ∑ i ∈ Finset.univ.erase k, θ i * X i ω)

  have hSmeas : MeasurableSet S := by
    have hm : Measurable (fun y : J → ℝ => ∑ j : J, θ j.1 * y j) := by
      exact Finset.measurable_sum Finset.univ (fun j _ =>
        measurable_const.mul (measurable_pi_apply j))
    exact hm measurableSet_Iio

  have hSlower : IsLowerSet S := by
    intro y z hzy hy
    dsimp [S] at hy ⊢
    exact lt_of_le_of_lt
      (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hzy j) (hθ j.1))) hy

  have hLmeas : MeasurableSet L := by
    change MeasurableSet (vec ⁻¹' S)
    exact hSmeas.preimage (measurable_pi_lambda vec (fun j => hX j.1))

  have hCmeas (m : ℕ) : MeasurableSet (C m) := by
    dsimp [C]
    exact measurableSet_le (hX k) measurable_const

  have hAmeas : MeasurableSet A := by
    have hAeq : A = Lᶜ := by ext ω; simp [hLcompl]
    rw [hAeq]
    exact hLmeas.compl

  have hwna_real (m : ℕ) : P.real (L ∩ C m) ≤ P.real L * P.real (C m) := by
    have hw := hWNA k S hSmeas hSlower (δ - 1 / ((m : ℝ) + 1))
    have hw' : P (L ∩ C m) ≤ P L * P (C m) := by
      simpa [L, C, Set.setOf_and] using hw
    rw [measureReal_def, measureReal_def, measureReal_def]
    have hc := (ENNReal.toReal_le_toReal (measure_ne_top P _)
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).2 hw'
    simpa [ENNReal.toReal_mul] using hc

  have hineq (m : ℕ) : P.real A * P.real (C m) ≤ P.real (A ∩ C m) := by
    have hset : A ∩ C m = C m \ (L ∩ C m) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_diff, hLcompl, Set.mem_compl_iff]
      tauto
    rw [hset, measureReal_diff (by intro ω hω; exact hω.2) (hLmeas.inter (hCmeas m))]
    have hcompl : P.real A = 1 - P.real L := by
      rw [show A = Lᶜ by ext ω; simp [hLcompl], measureReal_compl hLmeas]
      simp [measureReal_def]
    rw [hcompl]
    have hw := hwna_real m
    nlinarith

  have hCmono : Monotone C := by
    intro m n hmn
    intro ω hω
    dsimp [C] at hω ⊢
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    linarith

  have hBunion : (⋃ m, C m) = B := by
    ext ω
    constructor
    · simp only [Set.mem_iUnion]
      rintro ⟨m, hm⟩
      dsimp [C] at hm
      have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
      dsimp [B]
      linarith
    · intro hω
      dsimp [B] at hω
      have heps : 0 < δ - X k ω := by linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt heps
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      dsimp [C]
      linarith

  have hABunion : (⋃ m, A ∩ C m) = A ∩ B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨m, hmA, hmC⟩
      refine ⟨hmA, ?_⟩
      rw [← hBunion]
      exact Set.mem_iUnion.2 ⟨m, hmC⟩
    · rintro ⟨hmA, hmB⟩
      have hmU : ω ∈ ⋃ m, C m := by simpa [hBunion] using hmB
      rcases Set.mem_iUnion.1 hmU with ⟨m, hmC⟩
      exact ⟨m, hmA, hmC⟩

  have hlimC : Tendsto (fun m => P.real (C m)) atTop (nhds (P.real B)) := by
    have ht0 : Tendsto (P ∘ C) atTop (nhds (P (⋃ m, C m))) :=
      tendsto_measure_iUnion_atTop (μ := P) hCmono
    have ht : Tendsto (P ∘ C) atTop (nhds (P B)) := by simpa [hBunion] using ht0
    have ht1 := (ENNReal.tendsto_toReal (measure_ne_top P B)).comp ht
    simpa [Function.comp_def, measureReal_def] using ht1

  have hACmono : Monotone (fun m => A ∩ C m) := by
    intro m n hmn ω hω
    exact ⟨hω.1, hCmono hmn hω.2⟩

  have hlimAC : Tendsto (fun m => P.real (A ∩ C m)) atTop (nhds (P.real (A ∩ B))) := by
    have ht0 : Tendsto (P ∘ (fun m => A ∩ C m)) atTop (nhds (P (⋃ m, A ∩ C m))) :=
      tendsto_measure_iUnion_atTop (μ := P) hACmono
    have ht : Tendsto (P ∘ (fun m => A ∩ C m)) atTop (nhds (P (A ∩ B))) := by
      simpa [hABunion] using ht0
    have ht1 := (ENNReal.tendsto_toReal (measure_ne_top P (A ∩ B))).comp ht
    simpa [Function.comp_def, measureReal_def] using ht1

  have hfinal : P.real A * P.real B ≤ P.real (A ∩ B) :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul hlimC)) hlimAC hineq

  simpa only [A, B, Set.setOf_and] using hfinal

