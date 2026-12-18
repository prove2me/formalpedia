-- Prove2me | solution 1 for LocationPrivacy.step_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:12.684312+00:00
-- url     : https://prove2.me/submissions/0217019b-7d45-4c3a-b3f2-a6a55c953baa

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem
import Definitions.hex_61.hex_ff.Def_LocationPrivacy_LoggingModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open LocationPrivacy

namespace LocationPrivacyStep7Aux

variable {S 𝒳 A : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Logging law in lintegral form: `E[h(X) 𝕀[A = a]] = E[h(X) π^D(a | X)]`. -/
lemma lintegral_logging (P : Measure S) (X0 : S → 𝒳) (A0 : S → A) (πD : Kernel 𝒳 A)
    [IsMarkovKernel πD] [SFinite P]
    (hX : Measurable X0) (hA : Measurable A0)
    (hlog : P.map (fun s => (X0 s, A0 s)) = (P.map X0).compProd πD)
    (h : 𝒳 → ℝ≥0∞) (hh : Measurable h) (a : A) :
    ∫⁻ s, h (X0 s) * (A0 ⁻¹' {a}).indicator 1 s ∂P = ∫⁻ s, h (X0 s) * πD (X0 s) {a} ∂P := by
  have hind : Measurable (({a} : Set A).indicator (1 : A → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton a)
  have hm1 : Measurable (fun z : 𝒳 × A => h z.1 * ({a} : Set A).indicator 1 z.2) :=
    (hh.comp measurable_fst).mul (hind.comp measurable_snd)
  have hm2 : Measurable (fun x : 𝒳 => h x * πD x {a}) :=
    hh.mul (πD.measurable_coe (measurableSet_singleton a))
  have e1 : ∫⁻ s, h (X0 s) * (A0 ⁻¹' {a}).indicator 1 s ∂P
      = ∫⁻ z, h z.1 * ({a} : Set A).indicator 1 z.2 ∂(P.map (fun s => (X0 s, A0 s))) := by
    rw [lintegral_map hm1 (hX.prodMk hA)]
    rfl
  have e2 : ∫⁻ s, h (X0 s) * πD (X0 s) {a} ∂P = ∫⁻ x, h x * πD x {a} ∂(P.map X0) := by
    rw [lintegral_map hm2 hX]
  rw [e1, e2, hlog, Measure.lintegral_compProd hm1]
  refine lintegral_congr fun x => ?_
  simp only
  rw [lintegral_const_mul _ hind, lintegral_indicator_one (measurableSet_singleton a)]


/-- Step 3 ingredient: `E[𝕀[A = a] | X] = π^D(a | X)` a.s. -/
lemma condExp_logging (P : Measure S) [IsProbabilityMeasure P] (X0 : S → 𝒳) (A0 : S → A)
    (πD : Kernel 𝒳 A) [IsMarkovKernel πD]
    (hX : Measurable X0) (hA : Measurable A0)
    (hlog : P.map (fun s => (X0 s, A0 s)) = (P.map X0).compProd πD) (a : A) :
    (fun s => propensity πD (X0 s) a) =ᵐ[P]
      P[(A0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X0 inferInstance] := by
  have hm : MeasurableSpace.comap X0 inferInstance ≤ ‹MeasurableSpace S› := hX.comap_le
  have hpm : Measurable (fun x => propensity πD x a) :=
    (πD.measurable_coe (measurableSet_singleton a)).ennreal_toReal
  have hpb : ∀ x, 0 ≤ propensity πD x a ∧ propensity πD x a ≤ 1 := by
    intro x
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    unfold propensity
    have : πD x {a} ≤ 1 := prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hAa : MeasurableSet (A0 ⁻¹' {a}) := hA (measurableSet_singleton a)
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
  · exact (integrable_const (1 : ℝ)).indicator hAa
  · intro s _ _
    refine (Integrable.of_bound (hpm.comp hX).aestronglyMeasurable 1 ?_).integrableOn
    refine Eventually.of_forall fun x => ?_
    show ‖propensity πD (X0 x) a‖ ≤ 1
    rw [Real.norm_of_nonneg (hpb _).1]
    exact (hpb _).2
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := hs
    have hXB : MeasurableSet (X0 ⁻¹' B) := hX hB
    have hL := lintegral_logging P X0 A0 πD hX hA hlog (B.indicator 1)
      (measurable_one.indicator hB) a
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (hpb _).1)
        (hpm.comp hX).aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
        ((integrable_const (1 : ℝ)).indicator hAa).aestronglyMeasurable.restrict]
    congr 1
    rw [← lintegral_indicator hXB, ← lintegral_indicator hXB]
    calc _ = ∫⁻ s, B.indicator 1 (X0 s) * πD (X0 s) {a} ∂P := lintegral_congr fun x => ?_
      _ = ∫⁻ s, B.indicator 1 (X0 s) * (A0 ⁻¹' {a}).indicator 1 s ∂P := hL.symm
      _ = _ := lintegral_congr fun x => ?_
    · by_cases hx : X0 x ∈ B
      · have hx' : x ∈ X0 ⁻¹' B := hx
        simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        unfold propensity
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      · have hx' : x ∉ X0 ⁻¹' B := hx
        simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    · by_cases hx : X0 x ∈ B
      · have hx' : x ∈ X0 ⁻¹' B := hx
        simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        by_cases ha : x ∈ A0 ⁻¹' {a}
        · simp [Set.indicator_of_mem ha]
        · simp [Set.indicator_of_notMem ha]
      · have hx' : x ∉ X0 ⁻¹' B := hx
        simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  · exact ((hpm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable).aestronglyMeasurable

/-- Integrability of an inverse-propensity-weighted indicator: if `h ≥ 0` and
`h(x) π^D(a | x) ≤ C` then `h(X) 𝕀[A = a]` is integrable. -/
lemma integrable_ipw (P : Measure S) [IsProbabilityMeasure P] (X0 : S → 𝒳) (A0 : S → A)
    (πD : Kernel 𝒳 A) [IsMarkovKernel πD]
    (hX : Measurable X0) (hA : Measurable A0)
    (hlog : P.map (fun s => (X0 s, A0 s)) = (P.map X0).compProd πD) (a : A)
    (h : 𝒳 → ℝ) (hh : Measurable h) (hnn : ∀ x, 0 ≤ h x) (C : ℝ)
    (hC : ∀ x, h x * propensity πD x a ≤ C) :
    Integrable (fun s => h (X0 s) * (A0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) s) P := by
  have hAa : MeasurableSet (A0 ⁻¹' {a}) := hA (measurableSet_singleton a)
  refine ⟨((hh.comp hX).mul (measurable_const.indicator hAa)).aestronglyMeasurable, ?_⟩
  have hL := lintegral_logging P X0 A0 πD hX hA hlog (fun x => ENNReal.ofReal (h x))
    hh.ennreal_ofReal a
  have e1 : ∀ s, ‖h (X0 s) * (A0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) s‖ₑ =
      ENNReal.ofReal (h (X0 s)) * (A0 ⁻¹' {a}).indicator 1 s := by
    intro s
    by_cases ha : s ∈ A0 ⁻¹' {a}
    · simp [Set.indicator_of_mem ha, Real.enorm_of_nonneg (hnn _)]
    · simp [Set.indicator_of_notMem ha]
  show ∫⁻ s, ‖h (X0 s) * (A0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) s‖ₑ ∂P < ⊤
  simp_rw [e1]
  rw [hL]
  calc ∫⁻ s, ENNReal.ofReal (h (X0 s)) * πD (X0 s) {a} ∂P
      ≤ ∫⁻ _s, ENNReal.ofReal C ∂P := by
        refine lintegral_mono fun s => ?_
        have : πD (X0 s) {a} = ENNReal.ofReal (propensity πD (X0 s) a) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [this, ← ENNReal.ofReal_mul (hnn _)]
        exact ENNReal.ofReal_le_ofReal (hC _)
    _ < ⊤ := by simp


/-- Steps 2–6: the mean of one IPS summand. -/
lemma ipsTerm_mean {S 𝒳 Ω A : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ)
    (πD : Kernel 𝒳 A) (c : A → Ω → ℝ) (v : A → ℝ) (π : 𝒳 → A)
    (hdgp : IsLoggingDGP P X W Act Yp πD c) (hv : ∀ a, 0 ≤ v a) (hπ : Measurable π)
    (h_overlap : Overlap πD π) (h_unconf : Unconfounded P X Act Yp)
    (h_type : ClickMeanThroughType P X W Yp v c) :
    Integrable (ipsTerm π πD v X Act Yp 0) P ∧
      ∫ s, ipsTerm π πD v X Act Yp 0 s ∂P = value (jointLaw P X W) (clickReward v c) π := by
  classical
  have := hdgp.isProb
  have := hdgp.markov
  have hX := hdgp.measurable_X 0
  have hA := hdgp.measurable_Act 0
  have hW := hdgp.measurable_W 0
  have hm : MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳) ≤ ‹MeasurableSpace S› :=
    hX.comap_le
  set I : A → S → ℝ := fun a => (Act 0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) with hI
  set Y : A → S → ℝ := fun a s => Yp 0 s a with hY
  set hw : A → 𝒳 → ℝ := fun a x => v a * (if π x = a then 1 else 0) / propensity πD x a with hhw
  set E : A → Set S := fun a => X 0 ⁻¹' (π ⁻¹' {a}) with hE
  have hEm : ∀ a, MeasurableSet[(MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))] (E a) := fun a =>
    ⟨π ⁻¹' {a}, hπ (measurableSet_singleton a), rfl⟩
  have hEm' : ∀ a, MeasurableSet (E a) := fun a => hm _ (hEm a)
  have hYm : ∀ a, Measurable (Y a) := fun a => (measurable_pi_apply a).comp (hdgp.measurable_Yp 0)
  have hYb : ∀ a s, Y a s = 0 ∨ Y a s = 1 := fun a s => hdgp.binary 0 s a
  have hIm : ∀ a, Measurable (I a) := fun a =>
    measurable_const.indicator (hA (measurableSet_singleton a))
  have hIb : ∀ a s, I a s = 0 ∨ I a s = 1 := by
    intro a s
    by_cases h : s ∈ Act 0 ⁻¹' {a}
    · right; simp [hI, Set.indicator_of_mem h]
    · left; simp [hI, Set.indicator_of_notMem h]
  have hprop_m : ∀ a, Measurable (fun x => propensity πD x a) := fun a =>
    (πD.measurable_coe (measurableSet_singleton a)).ennreal_toReal
  have hprop_nn : ∀ x a, 0 ≤ propensity πD x a := fun _ _ => ENNReal.toReal_nonneg
  have hhw_m : ∀ a, Measurable (hw a) := by
    intro a
    refine (measurable_const.mul ?_).div (hprop_m a)
    exact Measurable.ite (hπ (measurableSet_singleton a)) measurable_const measurable_const
  have hhw_nn : ∀ a x, 0 ≤ hw a x := by
    intro a x
    refine div_nonneg (mul_nonneg (hv a) ?_) (hprop_nn x a)
    split_ifs <;> norm_num
  have hhw_prop : ∀ a x, hw a x * propensity πD x a = v a * (if π x = a then 1 else 0) := by
    intro a x
    by_cases h : π x = a
    · have hp : 0 < propensity πD x a := h ▸ h_overlap x
      simp only [hhw, if_pos h]
      field_simp
    · simp [hhw, if_neg h]
  have hbnd01 : ∀ f : S → ℝ, Measurable f → (∀ s, f s = 0 ∨ f s = 1) → Integrable f P := by
    intro f hf hb
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun s => ?_)
    rcases hb s with h | h <;> simp [h]
  have hg_int : ∀ a, Integrable (fun s => I a s * Y a s) P := by
    intro a
    refine hbnd01 _ ((hIm a).mul (hYm a)) fun s => ?_
    rcases hIb a s with h | h <;> rcases hYb a s with h' | h' <;> simp [h, h']
  have hT_int : ∀ a, Integrable (fun s => hw a (X 0 s) * (I a s * Y a s)) P := by
    intro a
    have hb := LocationPrivacyStep7Aux.integrable_ipw P (X 0) (Act 0) πD hX hA hdgp.logging a
      (hw a) (hhw_m a) (hhw_nn a) (v a) (fun x => by
        rw [hhw_prop]; split_ifs <;> simp [hv a])
    refine hb.mono' (((hhw_m a).comp hX).mul ((hIm a).mul (hYm a))).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    show ‖hw a (X 0 s) * (I a s * Y a s)‖ ≤ hw a (X 0 s) * I a s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hhw_nn a _)]
    refine mul_le_mul_of_nonneg_left ?_ (hhw_nn a _)
    rcases hIb a s with h | h <;> rcases hYb a s with h' | h' <;> simp [h, h']
  have hc_int : ∀ a, Integrable (fun s => c a (W 0 s)) P := fun a =>
    integrable_condExp.congr (hdgp.click a).2.symm
  -- the mean of each action's term
  have hmean : ∀ a, ∫ s, hw a (X 0 s) * (I a s * Y a s) ∂P = v a * ∫ s in E a, c a (W 0 s) ∂P := by
    intro a
    have hfm : StronglyMeasurable[(MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))] (fun s => hw a (X 0 s)) :=
      ((hhw_m a).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))) (μ := P)
      (f := fun s => hw a (X 0 s)) (g := fun s => I a s * Y a s) hfm (hT_int a) (hg_int a)
    have hind := (h_unconf a).2 {1} {a} (measurableSet_singleton 1) (measurableSet_singleton a)
    have e_g : ((fun s => Yp 0 s a) ⁻¹' {1} ∩ Act 0 ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) =
        fun s => I a s * Y a s := by
      funext s
      by_cases ha : s ∈ Act 0 ⁻¹' {a}
      · rcases hYb a s with h' | h'
        · have : s ∉ (fun s => Yp 0 s a) ⁻¹' {1} ∩ Act 0 ⁻¹' {a} := by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, not_and]
            intro h1; simp [hY] at h'; rw [h'] at h1; norm_num at h1
          simp [Set.indicator_of_notMem this, h', hI]
        · have : s ∈ (fun s => Yp 0 s a) ⁻¹' {1} ∩ Act 0 ⁻¹' {a} := ⟨h', ha⟩
          simp [Set.indicator_of_mem this, h', hI, Set.indicator_of_mem ha]
      · have : s ∉ (fun s => Yp 0 s a) ⁻¹' {1} ∩ Act 0 ⁻¹' {a} := fun h => ha h.2
        simp [Set.indicator_of_notMem this, hI, Set.indicator_of_notMem ha]
    have e_Y : ((fun s => Yp 0 s a) ⁻¹' {1}).indicator (fun _ => (1 : ℝ)) = Y a := by
      funext s
      rcases hYb a s with h' | h'
      · have : s ∉ (fun s => Yp 0 s a) ⁻¹' {1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]; simp [hY] at h'; rw [h']; norm_num
        simp [Set.indicator_of_notMem this, h']
      · have : s ∈ (fun s => Yp 0 s a) ⁻¹' {1} := h'
        simp [Set.indicator_of_mem this, h']
    rw [e_g, e_Y] at hind
    have hlogc := LocationPrivacyStep7Aux.condExp_logging P (X 0) (Act 0) πD hX hA hdgp.logging a
    calc ∫ s, hw a (X 0 s) * (I a s * Y a s) ∂P
        = ∫ s, (P[fun s => hw a (X 0 s) * (I a s * Y a s) | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s ∂P :=
          (integral_condExp hm).symm
      _ = ∫ s, hw a (X 0 s) * ((P[Y a | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s * propensity πD (X 0 s) a) ∂P := by
          apply integral_congr_ae
          filter_upwards [hpull, hind, hlogc] with s h1 h2 h3
          have h1' : (P[fun s => hw a (X 0 s) * (I a s * Y a s) | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s =
              hw a (X 0 s) * (P[fun s => I a s * Y a s | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s := h1
          rw [h1', h2, Pi.mul_apply, h3]
      _ = ∫ s, (E a).indicator (fun s => v a * (P[Y a | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s) s ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          have : hw a (X 0 s) * ((P[Y a | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s * propensity πD (X 0 s) a) =
              (hw a (X 0 s) * propensity πD (X 0 s) a) * (P[Y a | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s := by ring
          simp only
          rw [this, hhw_prop]
          by_cases h : π (X 0 s) = a
          · have hs : s ∈ E a := h
            rw [Set.indicator_of_mem hs, if_pos h, mul_one]
          · have hs : s ∉ E a := h
            rw [Set.indicator_of_notMem hs, if_neg h, mul_zero, zero_mul]
      _ = v a * ∫ s in E a, (P[Y a | (MeasurableSpace.comap (X 0) (inferInstance : MeasurableSpace 𝒳))]) s ∂P := by
          rw [integral_indicator (hEm' a), integral_const_mul]
      _ = v a * ∫ s in E a, c a (W 0 s) ∂P := by
          by_cases hva : v a = 0
          · simp [hva]
          congr 1
          rw [setIntegral_congr_ae (hEm' a) ((h_type a hva).mono fun s hs _ => hs)]
          exact setIntegral_condExp hm (hc_int a) (hEm a)
  -- decomposition of the IPS summand over actions
  have hdecomp : ipsTerm π πD v X Act Yp 0 = fun s => ∑ a, hw a (X 0 s) * (I a s * Y a s) := by
    funext s
    rw [Finset.sum_eq_single (Act 0 s)]
    · have hs : s ∈ Act 0 ⁻¹' {Act 0 s} := rfl
      simp only [hI, Set.indicator_of_mem hs, one_mul, hhw, hY]
      unfold ipsTerm obsOutcome
      by_cases h : Act 0 s = π (X 0 s)
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    · intro b _ hb
      have hs : s ∉ Act 0 ⁻¹' {b} := fun h => hb h.symm
      simp [hI, Set.indicator_of_notMem hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint0 : Integrable (ipsTerm π πD v X Act Yp 0) P := by
    rw [hdecomp]; exact integrable_finsetSum _ fun a _ => hT_int a
  refine ⟨hint0, ?_⟩
  -- the value as an integral over the sample space
  have hrm : Measurable (fun z : 𝒳 × Ω => clickReward v c (π z.1) z.2) := by
    have h1 : Measurable (fun p : A × Ω => clickReward v c p.1 p.2) :=
      measurable_from_prod_countable_right fun a => (hdgp.click a).1.const_mul (v a)
    exact h1.comp ((hπ.comp measurable_fst).prodMk measurable_snd)
  have hval : value (jointLaw P X W) (clickReward v c) π =
      ∫ s, clickReward v c (π (X 0 s)) (W 0 s) ∂P := by
    unfold value jointLaw
    rw [integral_map (hX.prodMk hW).aemeasurable hrm.aestronglyMeasurable]
  have hval2 : ∫ s, clickReward v c (π (X 0 s)) (W 0 s) ∂P =
      ∑ a, v a * ∫ s in E a, c a (W 0 s) ∂P := by
    have : (fun s => clickReward v c (π (X 0 s)) (W 0 s)) =
        fun s => ∑ a, (E a).indicator (fun s => v a * c a (W 0 s)) s := by
      funext s
      rw [Finset.sum_eq_single (π (X 0 s))]
      · have hs : s ∈ E (π (X 0 s)) := rfl
        rw [Set.indicator_of_mem hs]; rfl
      · intro b _ hb
        have hs : s ∉ E b := fun h => hb h.symm
        rw [Set.indicator_of_notMem hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, integral_finsetSum _ fun a _ => ((hc_int a).const_mul (v a)).indicator (hEm' a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator (hEm' a), integral_const_mul]
  rw [hval, hval2, hdecomp, integral_finsetSum _ fun a _ => hT_int a]
  exact Finset.sum_congr rfl fun a _ => hmean a


end LocationPrivacyStep7Aux

theorem solution {S 𝒳 Ω A : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ)
    (πD : Kernel 𝒳 A) (c : A → Ω → ℝ) (v : A → ℝ) (π : 𝒳 → A)
    (hdgp : IsLoggingDGP P X W Act Yp πD c) (hv : ∀ a, 0 ≤ v a) (hπ : Measurable π)
    (h_overlap : Overlap πD π) (h_unconf : Unconfounded P X Act Yp)
    (h_type : ClickMeanThroughType P X W Yp v c) :
    (∀ N : ℕ, 0 < N →
        Integrable (ipsEstimator π πD v X Act Yp N) P ∧
          ∫ s, ipsEstimator π πD v X Act Yp N s ∂P = value (jointLaw P X W) (clickReward v c) π) ∧
      ∀ᵐ s ∂P, Tendsto (fun N => ipsEstimator π πD v X Act Yp N s) atTop
        (𝓝 (value (jointLaw P X W) (clickReward v c) π)) := by
  classical
  have := hdgp.isProb
  obtain ⟨hint0, hmean0⟩ := LocationPrivacyStep7Aux.ipsTerm_mean P X W Act Yp πD c v π hdgp hv hπ
    h_overlap h_unconf h_type
  -- the IPS summand is a fixed measurable function of the record
  set G : 𝒳 × Ω × A × (A → ℝ) → ℝ := fun t =>
    (if t.2.2.1 = π t.1 then (1 : ℝ) else 0) / propensity πD t.1 t.2.2.1 * v t.2.2.1 *
      t.2.2.2 t.2.2.1 with hG
  have hGm : Measurable G := by
    have hH : Measurable (fun p : A × (𝒳 × (A → ℝ)) =>
        (if p.1 = π p.2.1 then (1 : ℝ) else 0) / propensity πD p.2.1 p.1 * v p.1 * p.2.2 p.1) := by
      refine measurable_from_prod_countable_right fun a => ?_
      have hs : MeasurableSet {z : 𝒳 × (A → ℝ) | a = π z.1} := by
        have : {z : 𝒳 × (A → ℝ) | a = π z.1} = (fun z : 𝒳 × (A → ℝ) => π z.1) ⁻¹' {a} := by
          ext z; simp [eq_comm]
        rw [this]; exact (hπ.comp measurable_fst) (measurableSet_singleton a)
      have h1 : Measurable (fun y : 𝒳 × (A → ℝ) => if a = π y.1 then (1 : ℝ) else 0) :=
        Measurable.ite hs measurable_const measurable_const
      have h2 : Measurable (fun y : 𝒳 × (A → ℝ) => propensity πD y.1 a) :=
        ((πD.measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp measurable_fst
      have h3 : Measurable (fun y : 𝒳 × (A → ℝ) => y.2 a) :=
        (measurable_pi_apply a).comp measurable_snd
      exact ((h1.div h2).mul_const (v a)).mul h3
    exact hH.comp (measurable_snd.snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.snd))
  have hTG : ∀ i, ipsTerm π πD v X Act Yp i = G ∘ record X W Act Yp i := fun i => rfl
  have hident : ∀ i, IdentDistrib (ipsTerm π πD v X Act Yp i) (ipsTerm π πD v X Act Yp 0) P P := by
    intro i; rw [hTG, hTG]; exact (hdgp.identDistrib i).comp hGm
  have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P)
      (fun i => ipsTerm π πD v X Act Yp i)) := by
    intro i j hij
    have h := (hdgp.indep.comp (fun _ => G) (fun _ => hGm)).indepFun hij
    simpa only [Function.onFun, hTG] using h
  have hint : ∀ i, Integrable (ipsTerm π πD v X Act Yp i) P := fun i =>
    (hident i).integrable_iff.2 hint0
  have hest : ∀ N, ipsEstimator π πD v X Act Yp N =
      fun s => (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ipsTerm π πD v X Act Yp i s := fun N => rfl
  refine ⟨fun N hN => ⟨?_, ?_⟩, ?_⟩
  · rw [hest]
    exact (integrable_finsetSum _ fun i _ => hint i).const_mul _
  · rw [hest, integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    rw [Finset.sum_congr rfl fun i _ => (hident i).integral_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hmean0]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · have hslln := strong_law_ae (μ := P) (fun i => ipsTerm π πD v X Act Yp i) hint0 hindep hident
    filter_upwards [hslln] with s hs
    rw [← hmean0]
    refine hs.congr fun N => ?_
    rw [hest]
    simp [smul_eq_mul, one_div]

