-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_frequency_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:57.034474+00:00
-- url     : https://prove2.me/submissions/60b6232c-877a-4153-8494-bb8e683f9009

import Mathlib

open Classical MeasureTheory ProbabilityTheory Finset in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (D : Measure Ω) [IsProbabilityMeasure D]
    (A : Set Ω) (hA : MeasurableSet A) (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m => D).real
        {S | (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ A).card : ℝ) + ε ≤ D.real A} ≤
      Real.exp (-2 * m * ε ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set Xf : Ω → ℝ := A.indicator (fun _ => (1 : ℝ)) with hXf
  have hXm : Measurable Xf := measurable_const.indicator hA
  have hint : ∫ ω, Xf ω ∂D = D.real A := by
    rw [hXf, show (fun _ : Ω => (1 : ℝ)) = 1 from rfl, integral_indicator_one hA]
  set Z : Ω → ℝ := fun ω => -Xf ω - ∫ ω, -Xf ω ∂D with hZ
  have hZsub : HasSubgaussianMGF Z ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) D := by
    apply hasSubgaussianMGF_of_mem_Icc (X := fun ω => -Xf ω) hXm.neg.aemeasurable
    refine ae_of_all _ fun ω => ?_
    simp only [hXf, Set.mem_Icc]
    by_cases h : ω ∈ A <;> simp [h]
  have hZval : ∀ ω, Z ω = D.real A - Xf ω := by
    intro ω; simp only [hZ, integral_neg, hint]; ring
  have hZm : Measurable Z := by
    have : Z = fun ω => D.real A - Xf ω := funext hZval
    rw [this]; exact measurable_const.sub hXm
  set μ := Measure.pi fun _ : Fin m => D with hμ
  have hind : iIndepFun (fun (i : Fin m) (S : Fin m → Ω) => Z (S i)) μ :=
    iIndepFun_pi (Ω := fun _ : Fin m => Ω) (μ := fun _ : Fin m => D) (𝓧 := fun _ => ℝ) (X := fun _ => Z) (fun _ => hZm.aemeasurable)
  have hsub : ∀ i ∈ (univ : Finset (Fin m)),
      HasSubgaussianMGF (fun S : Fin m → Ω => Z (S i)) ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) μ := by
    intro i _
    have hmap : μ.map (fun S : Fin m → Ω => S i) = D := (measurePreserving_eval _ i).map_eq
    rw [← hmap] at hZsub
    exact HasSubgaussianMGF.of_map (μ := μ) (Y := fun S : Fin m → Ω => S i)
      (measurePreserving_eval (fun _ : Fin m => D) i).measurable.aemeasurable hZsub
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub (ε := m * ε) (by positivity)
  have hc : ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
    ext; simp; norm_num
  rw [hc] at hH
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hH
  have hH' := hH.trans_eq (show Real.exp (-(↑m * ε) ^ 2 / (2 * ((m * (1 / 4) : NNReal) : ℝ))) =
      Real.exp (-2 * m * ε ^ 2) by congr 1; push_cast; field_simp; ring)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hH'
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  have hsum : ∑ i, Z (S i) = m * D.real A - ((univ.filter fun i => S i ∈ A).card : ℝ) := by
    simp only [hZval, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [natCast_card_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [hXf, Set.indicator]
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hS hmR.le
  rw [mul_add, ← mul_assoc, mul_one_div_cancel hmR.ne', one_mul] at this
  linarith
