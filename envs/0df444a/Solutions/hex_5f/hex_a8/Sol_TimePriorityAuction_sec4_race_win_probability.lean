-- Prove2me | solution 1 for TimePriorityAuction.sec4_race_win_probability
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:15.456484+00:00
-- url     : https://prove2.me/submissions/98ed93de-dd27-47fd-920a-59a425c451a9

import Mathlib


set_option autoImplicit false

open MeasureTheory ProbabilityTheory

open Set Filter Topology

open scoped ENNReal

private def tailSet (strict : Bool) (x : ℝ) := if strict then Ioi x else Ici x

private lemma tail (q : Bool) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (tailSet q x) = ENNReal.ofReal (Real.exp (-(r * max x 0))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hz : expMeasure r {x} = 0 :=
    withDensity_absolutelyContinuous volume (exponentialPDF r) (measure_singleton x)
  have e : expMeasure r (tailSet q x) = expMeasure r (Ioi x) := by
    cases q
    · exact (measure_congr (Ioi_ae_eq_Ici' hz)).symm
    · rfl
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (expMeasure r).real (Ioi x) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hr]
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; simp

private noncomputable def density {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (r i * Real.exp (-(∑ j, r j * max (x+d j) 0))) else 0

set_option maxHeartbeats 900000 in
private lemma raceLaw {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) {r : ι → ℝ} (hr : ∀ j, 0 < r j)
    (law : ∀ j, P.map (X j) = expMeasure (r j)) (i : ι) (q : ι → Bool)
    (d : ι → ℝ) (hd : d i = 0) :
    P {ω | ∀ j, j ≠ i → X j ω ∈ tailSet (q j) (X i ω + d j)} = ∫⁻ x, density r d i x := by
  let s := Finset.univ.erase i
  let Y := fun ω (j : s) => X j ω
  have hY : Measurable Y := measurable_pi_lambda _ (fun j => hm j)
  have hind : IndepFun (X i) Y P :=
    (hi.indepFun_finset {i} s (by simp [s]) hm).comp
      (measurable_pi_apply (⟨i,by simp⟩ : ({i} : Finset ι))) measurable_id
  let S := {p : ℝ × (s → ℝ) | ∀ j : s, p.2 j ∈ tailSet (q j) (p.1 + d j)}
  have hS : MeasurableSet S := by
    unfold S
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    unfold tailSet
    cases q j
    · exact measurableSet_le (measurable_fst.add_const _) ((measurable_pi_apply j).comp measurable_snd)
    · exact measurableSet_lt (measurable_fst.add_const _) ((measurable_pi_apply j).comp measurable_snd)
  have he : {ω | ∀ j, j ≠ i → X j ω ∈ tailSet (q j) (X i ω + d j)} =
      (fun ω => (X i ω, Y ω)) ⁻¹' S := by
    ext ω
    exact ⟨fun h j => h j (Finset.mem_erase.mp j.property).1,
      fun h j hj => h ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩⟩
  rw [he, ← Measure.map_apply ((hm i).prodMk hY) hS,
    hind.map_prod_eq_prod_map_map (hm i).aemeasurable hY.aemeasurable, law, Measure.prod_apply hS]
  have pdf : expMeasure (r i) = volume.withDensity (exponentialPDF (r i)) := rfl
  rw [pdf, lintegral_withDensity_eq_lintegral_mul volume (f := exponentialPDF (r i))
    (measurable_exponentialPDFReal (r i)).ennreal_ofReal (measurable_measure_prodMk_left hS)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · let A := fun j => tailSet (q j) (x + d j)
    have hA (j : ι) : MeasurableSet (A j) := by
      unfold A tailSet
      split
      · exact measurableSet_Ioi
      · exact measurableSet_Ici
    have ee : Y ⁻¹' (Prod.mk x ⁻¹' S) = ⋂ j ∈ s, X j ⁻¹' A j := by
      ext ω
      rw [mem_iInter₂]
      exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.property⟩
    rw [exponentialPDF_of_nonneg hx, Measure.map_apply hY (measurable_prodMk_left hS), ee,
      hi.meas_biInter (fun j _ => ⟨A j,hA j,rfl⟩)]
    have prob (j : ι) : P (X j ⁻¹' A j) = ENNReal.ofReal (Real.exp (-(r j * max (x+d j) 0))) := by
      rw [← Measure.map_apply (hm j) (hA j), law]
      exact tail (q j) (hr j) _
    simp_rw [prob]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.sum_neg_distrib, ← ENNReal.ofReal_mul (mul_nonneg (hr i).le
        (Real.exp_pos _).le), mul_assoc, ← Real.exp_add, ← neg_add, density, if_pos hx,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd, add_zero, max_eq_left hx]
  · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul, density, if_neg hx]

private lemma densityScale {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b : ℝ} (ha : 0 < a) {x : ℝ}
    (e : 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b) :
    density r d i x = ENNReal.ofReal (r i / a * Real.exp (-b)) * exponentialPDF a x := by
  unfold density
  split_ifs with h
  · rw [exponentialPDF_of_nonneg h, ← ENNReal.ofReal_mul (by positivity), e h,
      neg_add, Real.exp_add]
    congr 1
    field_simp
  · rw [exponentialPDF_of_neg (lt_of_not_ge h), mul_zero]

private lemma totalDensity {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b : ℝ} (ha : 0 < a) (e : ∀ x : ℝ, 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b) :
    (∫⁻ x, density r d i x).toReal = r i / a * Real.exp (-b) := by
  simp_rw [fun x => densityScale r d i hi ha (e x)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one ha, mul_one, ENNReal.toReal_ofReal (by positivity)]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (k : Fin N → ℝ)
    (hk : ∀ j, 0 < k j) (X : Fin N → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hlaw : ∀ j, P.map (X j) = expMeasure (k j * lam)) (i : Fin N) :
    P.real {ω | ∀ j, j ≠ i → X i ω ≤ X j ω} =
      k i / (k i + ∑ j ∈ Finset.univ.erase i, k j) := by
  let r := fun j => k j * lam
  have hr : ∀ j, 0 < r j := fun j => mul_pos (hk j) hlam
  have hs : 0 < ∑ j, k j := Finset.sum_pos (fun j _ => hk j) ⟨i,Finset.mem_univ i⟩
  have h := raceLaw hXm hind hr hlaw i (fun _ => false) (fun _ => 0) rfl
  simp only [tailSet, Bool.false_eq_true, if_false, add_zero, mem_Ici] at h
  unfold Measure.real
  rw [h, totalDensity r _ i (hr i) (mul_pos hs hlam) (b := 0)]
  · rw [neg_zero, Real.exp_zero, mul_one, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    unfold r
    field_simp
  · intro x hx
    simp only [r, add_zero, max_eq_left hx, Finset.sum_mul]
