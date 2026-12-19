-- Prove2me | solution 1 for TimePriorityAuction.sec4_timeboost_payoffs
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:16.25895+00:00
-- url     : https://prove2.me/submissions/6f7f8ced-d902-44d8-a509-c86e898f286c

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

private lemma boostedDensity {ι : Type*} [Fintype ι] (r d : ι → ℝ) (i : ι) (hi : 0 < r i)
    {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (e : ∀ x : ℝ, 0 ≤ x → ∑ j, r j * max (x+d j) 0 = a*x + b * max (x-T) 0) :
    (∫⁻ x, density r d i x).toReal =
      r i / a * (1 - b / (a+b) * Real.exp (-(a*T))) := by
  have hab := add_pos ha hb
  have low : ∫⁻ x in Iic T, density r d i x =
      ENNReal.ofReal (r i / a) * ENNReal.ofReal (1 - Real.exp (-(a*T))) := by
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun x => ENNReal.ofReal (r i / a) *
      exponentialPDF a x) (by
        intro x hx
        have he := densityScale r d i hi ha (b := 0) (x := x) (fun h => by
          rw [e x h, max_eq_right (sub_nonpos.mpr hx), mul_zero])
        simpa using he)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exponentialPDF_eq_antiDeriv ha, if_pos hT]
  have high : ∫⁻ x in Ioi T, density r d i x =
      ENNReal.ofReal (r i / (a+b) * Real.exp (-(-(b*T)))) *
        ENNReal.ofReal (Real.exp (-((a+b)*T))) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x =>
      ENNReal.ofReal (r i / (a+b) * Real.exp (-(-(b*T)))) * exponentialPDF (a+b) x) (by
        intro x hx
        exact densityScale r d i hi hab (b := -(b*T)) (fun h => by
          rw [e x h, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]; ring))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← withDensity_apply _ measurableSet_Ioi]
    exact congrArg (_ * ·) (by simpa only [tailSet, if_true, max_eq_left hT] using! tail true hab T)
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := T)), compl_Iic, low, high,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hT)))),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    mul_assoc (r i / (a+b)), ← Real.exp_add,
    show -(-(b*T)) + -((a+b)*T) = -(a*T) by ring]
  field_simp
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (hm : 1 ≤ m) (lam T : ℝ) (hlam : 0 < lam) (hT : 0 ≤ T)
    (kw : ℝ) (hkw : 0 < kw) (kl : Fin m → ℝ) (hkl : ∀ j, 0 < kl j)
    (X : Option (Fin m) → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw_w : P.map (X none) = expMeasure (kw * lam))
    (hlaw_l : ∀ j, P.map (X (some j)) = expMeasure (kl j * lam)) :
    P.real {ω | ∀ j, X none ω - T ≤ X (some j) ω} =
        1 - (∑ j, kl j) / (kw + ∑ j, kl j) * Real.exp (-(kw * lam * T)) ∧
    ∀ j : Fin m,
      P.real {ω | (∀ j', j' ≠ j → X (some j) ω < X (some j') ω) ∧
          X (some j) ω ≤ X none ω - T} =
        kl j / (kw + ∑ j', kl j') * Real.exp (-(kw * lam * T)) := by
  let r := fun a : Option (Fin m) => (a.elim kw kl) * lam
  have hr : ∀ a, 0 < r a := by
    rintro (_|j)
    · exact mul_pos hkw hlam
    · exact mul_pos (hkl j) hlam
  have hlaw : ∀ a, P.map (X a) = expMeasure (r a) := by
    rintro (_|j)
    · exact hlaw_w
    · exact hlaw_l j
  let L := ∑ j, kl j
  have hL : 0 < L := Finset.sum_pos (fun j _ => hkl j)
    ⟨⟨0,hm⟩, Finset.mem_univ _⟩
  have hK := add_pos hkw hL
  constructor
  · let d := fun a : Option (Fin m) => a.elim (0 : ℝ) (fun _ => -T)
    have e : {ω | ∀ j, X none ω - T ≤ X (some j) ω} =
        {ω | ∀ a, a ≠ none → X a ω ∈ tailSet false (X none ω + d a)} := by
      ext ω
      simp [tailSet, Option.forall, d, sub_eq_add_neg]
    unfold Measure.real
    rw [e, raceLaw hXm hind hr hlaw none (fun _ => false) d rfl,
      boostedDensity r d none (hr _) (mul_pos hkw hlam) (mul_pos hL hlam) hT]
    · change kw * lam / _ * _ = _
      rw [← add_mul]
      change _ = 1 - L / (kw + L) * _
      field_simp
    · intro x hx
      rw [Fintype.sum_option]
      simp [r, d, L, max_eq_left hx, sub_eq_add_neg, Finset.sum_mul]
  · intro j
    let d := fun a : Option (Fin m) => a.elim T (fun _ => 0)
    let q := fun a : Option (Fin m) => a.isSome
    have e : {ω | (∀ j', j' ≠ j → X (some j) ω < X (some j') ω) ∧ X (some j) ω ≤ X none ω - T} =
        {ω | ∀ a, a ≠ some j → X a ω ∈ tailSet (q a) (X (some j) ω + d a)} := by
      ext ω
      simp [tailSet, Option.forall, d, q, le_sub_iff_add_le, and_comm]
    unfold Measure.real
    rw [e, raceLaw hXm hind hr hlaw (some j) q d rfl,
      totalDensity r d (some j) (hr _) (mul_pos hK hlam) (b := kw*lam*T)]
    · change kl j * lam / _ * _ = kl j / (kw + L) * _
      field_simp
    · intro x hx
      rw [Fintype.sum_option]
      simp only [r, d, Option.elim, add_zero, max_eq_left hx, max_eq_left (add_nonneg hx hT),
        ← Finset.sum_mul]
      unfold L
      ring
