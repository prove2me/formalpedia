-- Prove2me | solution 1 for HunterPDE.Hyperbolic.abstract_energy_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:35:21.066967+00:00
-- url     : https://prove2.me/submissions/32d13b9b-1e5c-4ac5-8fa2-ac27b969ad58

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv

-- ===== Common =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypW

/-- test functions on `(0,T)` -/
def IsTestFn (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 T

lemma weak_deriv_of_ac {T : ℝ} (hT : 0 ≤ T) {y y' : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval y 0 T)
    (hd : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt y (y' t) t) (φ : ℝ → ℝ)
    (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * y t = -∫ t in Ioo 0 T, φ t * y' t := by
  obtain ⟨hφs, -, hφt⟩ := hφ
  have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
    (hφs.contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
  have key := hac.integral_mul_deriv_eq_deriv_mul hφac
  have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφt h; simp at this)
  have hTT : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφt h; simp at this)
  rw [h0, hTT] at key
  simp only [mul_zero, sub_zero] at key
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at key
  have hcongr : ∫ t in Ioo 0 T, deriv y t * φ t = ∫ t in Ioo 0 T, φ t * y' t := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hd] with t ht htI
    rw [(ht htI).deriv, mul_comm]
  rw [← hcongr]
  simp_rw [mul_comm (deriv φ _) (y _)]
  rw [key]
  ring

/-- The weak derivative of the primitive `y0 + ∫₀ᵗ g` is `g`. -/
lemma primitive_weak_deriv {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T))
    (y0 : ℝ) (φ : ℝ → ℝ) (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * (y0 + ∫ s in (0:ℝ)..t, g s) = -∫ t in Ioo 0 T, φ t * g t := by
  have hu : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le hT.le
  have hgI : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hg
  have hZac : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0:ℝ)..t, g s) 0 T :=
    hgI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hu, hT.le])
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => y0) 0 T :=
    ((LipschitzWith.const (α := ℝ) y0).lipschitzOnWith (s := uIcc (0:ℝ) T)).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t => y0 + ∫ s in (0:ℝ)..t, g s) 0 T :=
    hconst.add hZac
  refine weak_deriv_of_ac hT.le hac ?_ φ hφ
  have h1 := hgI.ae_hasDerivAt_integral
  filter_upwards [h1] with t ht htT
  have htI : t ∈ uIcc 0 T := by rw [hu]; exact Ioo_subset_Icc_self htT
  have h0 : (0:ℝ) ∈ uIcc 0 T := by simp [hu, hT.le]
  exact (ht htI 0 h0).const_add y0

lemma test_zero_off {T : ℝ} {φ : ℝ → ℝ} (hφ : IsTestFn T φ) {t : ℝ} (ht : t ∉ Ioo 0 T) :
    φ t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => ht (hφ.2.2 h))

lemma exists_Icc_of_compact {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : IsCompact S) (hST : S ⊆ Ioo 0 T) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧ S ⊆ Icc a b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨T / 3, 2 * T / 3, by positivity, by linarith, by linarith, empty_subset _⟩
  · have ha : sInf S ∈ S := hS.sInf_mem hne
    have hb : sSup S ∈ S := hS.sSup_mem hne
    exact ⟨sInf S, sSup S, (hST ha).1, csInf_le hS.bddBelow hb, (hST hb).2,
      fun x hx => ⟨csInf_le hS.bddBelow hx, le_csSup hS.bddAbove hx⟩⟩

lemma primitive_test {T : ℝ} (hT : 0 < T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hsupp : ∀ t, t ∉ Icc a b → χ t = 0)
    (hint : ∫ t, χ t = 0) :
    IsTestFn T (fun t => ∫ s in (0:ℝ)..t, χ s) ∧
      deriv (fun t => ∫ s in (0:ℝ)..t, χ s) = χ := by
  have hderiv : ∀ x, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, χ s) (χ x) x := fun x =>
    (hχ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd : deriv (fun t => ∫ s in (0:ℝ)..t, χ s) = χ := funext fun x => (hderiv x).deriv
  have hz : ∀ t, t ∉ Icc a b → ∫ s in (0:ℝ)..t, χ s = 0 := by
    intro t ht
    rcases lt_or_ge t a with hta | hta
    · have : ∀ s ∈ uIcc (0:ℝ) t, χ s = 0 := by
        intro s hs
        apply hsupp
        intro hsI
        have : s ≤ max 0 t := hs.2
        have := max_lt ha hta
        linarith [hsI.1]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) this]
      simp
    · have htb : b < t := by
        by_contra hh
        exact ht ⟨hta, not_lt.mp hh⟩
      have h0t : 0 ≤ t := by linarith
      have hcompl : ∀ x, x ∉ Ioc 0 t → χ x = 0 := by
        intro x hx
        apply hsupp
        intro hxI
        exact hx ⟨ha.trans_le hxI.1, hxI.2.trans htb.le⟩
      rw [intervalIntegral.integral_of_le h0t, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      exact hint
  refine ⟨⟨?_, ?_, ?_⟩, hd⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hderiv x).differentiableAt, by rw [hd]; exact hχ⟩
  · exact HasCompactSupport.intro isCompact_Icc hz
  · have : tsupport (fun t => ∫ s in (0:ℝ)..t, χ s) ⊆ Icc a b :=
      closure_minimal (fun t ht => by_contra fun h => ht (hz t h)) isClosed_Icc
    exact this.trans fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩

lemma exists_unit_test {T : ℝ} (hT : 0 < T) :
    ∃ φ0 : ℝ → ℝ, IsTestFn T φ0 ∧ ∫ t, φ0 t = 1 := by
  let b : ContDiffBump (T / 2 : ℝ) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  have hI : 0 < ∫ t, b t := b.integral_pos
  refine ⟨fun t => (∫ s, b s)⁻¹ * b t, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_const.mul b.contDiff
  · exact b.hasCompactSupport.mul_left
  · have h1 : tsupport (fun t => (∫ s, b s)⁻¹ * b t) ⊆ tsupport b :=
      closure_mono (Function.support_mul_subset_right (fun _ => (∫ s, b s)⁻¹) b)
    refine h1.trans ?_
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have : b.rOut = T / 4 := rfl
    rw [this] at hx
    constructor <;> linarith [hx.1, hx.2]
  · simp only
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

lemma test_mul_int {T : ℝ} {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) : IntegrableOn (fun t => φ t * f t) (Ioo 0 T) := by
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
  exact Integrable.bdd_mul hf hφc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma dbr_core {T : ℝ} (hT : 0 < T) {k : ℝ → ℝ} (hk : IntegrableOn k (Ioo 0 T))
    (h : ∀ φ, IsTestFn T φ → ∫ t in Ioo 0 T, deriv φ t * k t = 0) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), k t = C := by
  obtain ⟨φ0, hφ0, hφ0I⟩ := exists_unit_test hT
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ t in Ioo 0 T, φ0 t * k t := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  have hmem : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hloc : LocallyIntegrableOn (fun t => k t - C) (Ioo 0 T) (volume.restrict (Ioo 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
    exact (hk.sub (integrable_const C)).locallyIntegrable.locallyIntegrableOn _
  have hz := (isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [hz, hmem] with t ht1 ht2
    have := ht1 ht2
    linarith
  · intro g hgs hgc hgt
    have hgT : IsTestFn T g := ⟨hgs, hgc, hgt⟩
    -- the primitive of `g - (∫ g) φ0`
    obtain ⟨a, b, ha, hab, hb, hsub⟩ := exists_Icc_of_compact hT (hgc.isCompact.union hφ0.2.1.isCompact)
      (union_subset hgt hφ0.2.2)
    have hgi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
    have hφi : Integrable φ0 := hφ0.1.continuous.integrable_of_hasCompactSupport hφ0.2.1
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ t, g t := ⟨_, rfl⟩
    have hχs : ∀ t, t ∉ Icc a b → g t - I * φ0 t = 0 := by
      intro t ht
      have h1 : t ∉ tsupport g := fun h' => ht (hsub (Or.inl h'))
      have h2 : t ∉ tsupport φ0 := fun h' => ht (hsub (Or.inr h'))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
      ring
    have hχint : ∫ t, (g t - I * φ0 t) = 0 := by
      rw [integral_sub hgi (hφi.const_mul I), integral_const_mul, hφ0I, ← hI]
      ring
    obtain ⟨hX, hXd⟩ := primitive_test hT (χ := fun t => g t - I * φ0 t)
      (hgs.sub (contDiff_const.mul hφ0.1)) ha hab hb hχs hχint
    have hkey := h _ hX
    rw [hXd] at hkey
    have e1 : IntegrableOn (fun t => g t * k t) (Ioo 0 T) := test_mul_int hgs.continuous hgc hk
    have e2 : IntegrableOn (fun t => φ0 t * k t) (Ioo 0 T) :=
      test_mul_int hφ0.1.continuous hφ0.2.1 hk
    have e3 : ∫ t in Ioo 0 T, (g t - I * φ0 t) * k t =
        (∫ t in Ioo 0 T, g t * k t) - I * ∫ t in Ioo 0 T, φ0 t * k t := by
      rw [← integral_const_mul, ← integral_sub e1 (e2.const_mul I)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [e3] at hkey
    have e4 : ∫ t in Ioo 0 T, g t = I := by
      rw [hI]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        test_zero_off hgT ht
    have e5 : ∫ x, g x • (k x - C) ∂(volume.restrict (Ioo 0 T)) =
        (∫ t in Ioo 0 T, g t * k t) - C * ∫ t in Ioo 0 T, g t := by
      have hg1 : IntegrableOn g (Ioo 0 T) := hgi.integrableOn
      rw [← integral_const_mul, ← integral_sub e1 (hg1.const_mul C)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e5, e4]
    rw [← hC] at hkey
    linarith

theorem dbr_scalar {T : ℝ} (hT : 0 < T) {h w : ℝ → ℝ} (hh : IntegrableOn h (Ioo 0 T))
    (hw : IntegrableOn w (Ioo 0 T))
    (hweak : ∀ φ, IsTestFn T φ →
      ∫ t in Ioo 0 T, deriv φ t * h t = -∫ t in Ioo 0 T, φ t * w t) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), h t = C + ∫ s in (0:ℝ)..t, w s := by
  have hwI : IntervalIntegrable w volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw
  have hYc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have hI : IntegrableOn w (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rwa [uIcc_of_le hT.le] at this
  have hYi : IntegrableOn (fun t => ∫ s in (0:ℝ)..t, w s) (Ioo 0 T) :=
    (hYc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := dbr_core hT (k := fun t => h t - ∫ s in (0:ℝ)..t, w s) (hh.sub hYi) (by
    intro φ hφ
    have hd : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
    have hdc : HasCompactSupport (deriv φ) := hφ.2.1.deriv
    have e1 := test_mul_int hd hdc hh
    have e2 := test_mul_int hd hdc hYi
    have e3 := primitive_weak_deriv hT hw 0 φ hφ
    simp only [zero_add] at e3
    have e4 : ∫ t in Ioo 0 T, deriv φ t * (h t - ∫ s in (0:ℝ)..t, w s) =
        (∫ t in Ioo 0 T, deriv φ t * h t) - ∫ t in Ioo 0 T, deriv φ t * ∫ s in (0:ℝ)..t, w s := by
      rw [← integral_sub e1 e2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [e4, e3, hweak φ hφ]
    ring)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  linarith



/-- A continuous function on `[0,T]` with weak derivative `w ∈ L¹` satisfies the fundamental theorem of calculus. -/
theorem ftc_of_weak {T : ℝ} (hT : 0 < T) {h w : ℝ → ℝ} (hhc : ContinuousOn h (Icc 0 T))
    (hw : IntegrableOn w (Ioo 0 T))
    (hweak : ∀ φ, IsTestFn T φ →
      ∫ t in Ioo 0 T, deriv φ t * h t = -∫ t in Ioo 0 T, φ t * w t) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, h t - h s = ∫ r in s..t, w r := by
  have hhI : IntegrableOn h (Ioo 0 T) := (hhc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := dbr_scalar hT hhI hw hweak
  have hI : IntegrableOn w (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)
  have hYc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rwa [uIcc_of_le hT.le] at this
  have hEq : EqOn h (fun t => C + ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have h1 : EqOn h (fun t => C + ∫ s in (0:ℝ)..t, w s) (Ioo 0 T) :=
      Measure.eqOn_open_of_ae_eq hC isOpen_Ioo (hhc.mono Ioo_subset_Icc_self)
        ((continuousOn_const.add hYc).mono Ioo_subset_Icc_self)
    exact h1.of_subset_closure hhc (continuousOn_const.add hYc) Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  intro s hs t ht
  have hsI : IntervalIntegrable w volume 0 s := by
    refine (hI.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hT.le]; intro x hx
    rw [uIcc_of_le hs.1] at hx; exact ⟨hx.1, hx.2.trans hs.2⟩
  have htI : IntervalIntegrable w volume 0 t := by
    refine (hI.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hT.le]; intro x hx
    rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩
  rw [hEq ht, hEq hs, ← intervalIntegral.integral_interval_sub_left htI hsI]
  ring


/-! ## Vector-valued weak derivatives (the `HasWeakTimeDeriv` of the mission) -/

open HunterPDE.Hyperbolic

section vec
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma smul_integrableOn {T : ℝ} {Φ : ℝ → X} (hΦ : LocallyIntegrableOn Φ (Ioo 0 T))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ Ioo 0 T) :
    IntegrableOn (fun t => φ t • Φ t) (Ioo 0 T) := by
  have hK : IntegrableOn Φ (tsupport φ) := hΦ.integrableOn_compact_subset hφt hφs.isCompact
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
  have h1 : IntegrableOn (fun t => φ t • Φ t) (tsupport φ) :=
    hK.bdd_smul C hφc.aestronglyMeasurable.restrict (Eventually.of_forall hC)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioo fun t ht => ?_
  rw [image_eq_zero_of_notMem_tsupport ht.2, zero_smul]

lemma hwd_congr {T : ℝ} {u u' w w' : ℝ → X} (h : HasWeakTimeDeriv T u w)
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] u') (hw : w =ᵐ[volume.restrict (Ioo 0 T)] w') :
    HasWeakTimeDeriv T u' w' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.congr hu, h2.congr hw, fun φ hφ hφs hφt => ?_⟩
  have e1 : ∫ t in Ioo 0 T, deriv φ t • u t = ∫ t in Ioo 0 T, deriv φ t • u' t :=
    integral_congr_ae (hu.mono fun t ht => by simp only [ht])
  have e2 : ∫ t in Ioo 0 T, φ t • w t = ∫ t in Ioo 0 T, φ t • w' t :=
    integral_congr_ae (hw.mono fun t ht => by simp only [ht])
  rw [← e1, ← e2]; exact h3 φ hφ hφs hφt

variable [CompleteSpace X]

/-- A weak derivative composed with a continuous linear functional. -/
lemma hwd_comp {T : ℝ} {u w : ℝ → X} (h : HasWeakTimeDeriv T u w) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y) :
    HasWeakTimeDeriv T (fun t => L (u t)) (fun t => L (w t)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun φ hφ hφs hφt => ?_⟩
  · intro x hx
    obtain ⟨s, hs, hi⟩ := h1 x hx
    exact ⟨s, hs, L.integrable_comp hi⟩
  · intro x hx
    obtain ⟨s, hs, hi⟩ := h2 x hx
    exact ⟨s, hs, L.integrable_comp hi⟩
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdc : HasCompactSupport (deriv φ) := hφs.deriv
  have hdt : tsupport (deriv φ) ⊆ Ioo 0 T := (tsupport_deriv_subset).trans hφt
  have i1 := smul_integrableOn h1 hd hdc hdt
  have i2 := smul_integrableOn h2 hφ.continuous hφs hφt
  have e := h3 φ hφ hφs hφt
  have e1 : ∫ t in Ioo 0 T, deriv φ t • L (u t) = L (∫ t in Ioo 0 T, deriv φ t • u t) := by
    rw [← L.integral_comp_comm i1]; simp only [map_smul]
  have e2 : ∫ t in Ioo 0 T, φ t • L (w t) = L (∫ t in Ioo 0 T, φ t • w t) := by
    rw [← L.integral_comp_comm i2]; simp only [map_smul]
  rw [e1, e2, e, map_neg]

lemma hwd_scalar {T : ℝ} {u w : ℝ → X} (h : HasWeakTimeDeriv T u w) (L : X →L[ℝ] ℝ) :
    ∀ φ, IsTestFn T φ → ∫ t in Ioo 0 T, deriv φ t * L (u t) = -∫ t in Ioo 0 T, φ t * L (w t) := by
  intro φ hφ
  have := (hwd_comp h L).2.2 φ hφ.1 hφ.2.1 hφ.2.2
  simpa only [smul_eq_mul] using this

/-- Two functions continuous on `[0,T]` that agree a.e. on `(0,T)` agree on `[0,T]`. -/
lemma eqOn_Icc_of_ae {T : ℝ} (hT : 0 < T) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ → Y} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h : f =ᵐ[volume.restrict (Ioo 0 T)] g) : EqOn f g (Icc 0 T) := by
  have h1 : EqOn f g (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      (hg.mono Ioo_subset_Icc_self)
  exact h1.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])

/-- Fundamental theorem of calculus for a continuous function with an integrable weak
derivative. -/
theorem ftc_vec {T : ℝ} (hT : 0 < T) {u w : ℝ → X} (h : HasWeakTimeDeriv T u w)
    (huc : ContinuousOn u (Icc 0 T)) (hw : IntegrableOn w (Ioo 0 T)) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, u t - u s = ∫ r in s..t, w r := by
  intro s hs t ht
  have hI : IntegrableOn w (uIcc s t) := by
    refine ((integrableOn_Icc_iff_integrableOn_Ioc).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)).mono_set ?_
    intro x hx
    rcases le_total s t with hst | hst
    · rw [uIcc_of_le hst] at hx; exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    · rw [uIcc_of_ge hst] at hx; exact ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩
  have hII : IntervalIntegrable w volume s t := hI.intervalIntegrable
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L => ?_
  have hsc := ftc_of_weak hT (h := fun t => L (u t)) (w := fun t => L (w t))
    (L.continuous.comp_continuousOn huc) (L.integrable_comp hw) (hwd_scalar h L) s hs t ht
  rw [map_sub, map_sub, hsc, L.intervalIntegral_comp_comm hII, sub_self]

end vec

/-! ## Grönwall -/

theorem gronwall_int {T D c : ℝ} (hc : 0 ≤ c) {N : ℝ → ℝ} (hN : ContinuousOn N (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, N t ≤ D + c * ∫ s in (0:ℝ)..t, N s) :
    ∀ t ∈ Icc 0 T, N t ≤ D * Real.exp (c * t) := by
  intro t ht
  set G : ℝ → ℝ := fun x => D + c * ∫ s in (0:ℝ)..x, N s with hG
  have hNi : IntegrableOn N (Icc 0 T) := hN.integrableOn_Icc
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := N) (a := 0) (b := T)
      (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact hNi)
    rw [uIcc_of_le (ht.1.trans ht.2)] at this
    exact continuousOn_const.add (this.const_smul c)
  have hder : ∀ x ∈ Ico 0 T, HasDerivWithinAt G (c * N x) (Ici x) x := by
    intro x hx
    have hcw : ContinuousWithinAt N (Icc x T) x :=
      (hN x ⟨hx.1, hx.2.le⟩).mono (Icc_subset_Icc hx.1 le_rfl)
    have hint : IntervalIntegrable N volume 0 x :=
      (hNi.mono_set (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter N (𝓝[>] x) volume := by
      refine ⟨Ioo x T, Ioo_mem_nhdsGT hx.2, ?_⟩
      exact (hN.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 le_rfl))).aestronglyMeasurable
        measurableSet_Ioo
    have hcw' : ContinuousWithinAt N (Ioi x) x := by
      refine (hcw.mono_of_mem_nhdsWithin ?_)
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact ⟨hy.1.le, hy.2.le⟩
    have h2 : HasDerivWithinAt (fun x => ∫ s in (0:ℝ)..x, N s) (N x) (Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x) hint hmeas hcw'
    exact (h2.const_mul c).const_add D
  have hbound : ∀ x ∈ Ico 0 T, c * N x ≤ c * G x + 0 := by
    intro x hx
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (hb x ⟨hx.1, hx.2.le⟩) hc
  have hG0 : G 0 ≤ D := by simp [hG]
  have := le_gronwallBound_of_liminf_deriv_right_le hGc
    (fun x hx r hr => (hder x hx).liminf_right_slope_le hr) hG0 hbound t ht
  rw [gronwallBound_ε0, sub_zero] at this
  exact (hb t ht).trans this

end HypW

-- ===== ACCalc =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section prim
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `f` is the primitive of the integrable `f'` on `[a, b]`. -/
def IsPrim (f f' : ℝ → X) (a b : ℝ) : Prop :=
  IntegrableOn f' (Icc a b) ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f t - f s = ∫ r in s..t, f' r

lemma IsPrim.intervalIntegrable {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f' volume s t := by
  refine (h.1.mono_set ?_).intervalIntegrable
  intro x hx
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at hx; exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  · rw [uIcc_of_ge hst] at hx; exact ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩

lemma IsPrim.eq_add {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, f t = f a + ∫ r in a..t, f' r := by
  intro t ht
  rw [← h.2 a ⟨le_rfl, hab⟩ t ht]; abel

lemma IsPrim.continuousOn {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) :
    ContinuousOn f (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f') (a := a)
      (b := b) (by rw [uIcc_of_le hab]; exact h.1)
    rw [uIcc_of_le hab] at hc
    exact (continuousOn_const.add hc).congr fun t ht => h.eq_add hab t ht
  · rw [Icc_eq_empty (not_le.2 hab)]; exact continuousOn_empty _

lemma IsPrim.hasDerivAt_ae {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) :
    ∀ᵐ t, t ∈ Ioo a b → HasDerivAt f (f' t) t := by
  rcases le_or_gt a b with hab | hab
  · have hI : IntervalIntegrable f' volume a b := h.intervalIntegrable ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    filter_upwards [hI.ae_hasDerivAt_integral] with t ht htI
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self htI
    have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
    have hd := (ht hu a ha).const_add (f a)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    exact h.eq_add hab s (Ioo_subset_Icc_self hs)
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hab.le)

lemma IsPrim.norm_sub_le {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖f t - f s‖ ≤ ∫ r in s..t, ‖f' r‖ := by
  rw [h.2 s hs t ht]; exact intervalIntegral.norm_integral_le_integral_norm hst

end prim

/-- Domination criterion for absolute continuity. -/
lemma ac_of_dominated {Y : Type*} [PseudoMetricSpace Y] {φ : ℝ → Y} {ψ : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hd : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (φ s) (φ t) ≤ C * dist (ψ s) (ψ t)) :
    AbsolutelyContinuousOnInterval φ a b := by
  rw [absolutelyContinuousOnInterval_iff] at hψ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hψ (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have h1 := hδ' E hE hlen
  calc ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, C * dist (ψ (E.2 i).1) (ψ (E.2 i).2) :=
        Finset.sum_le_sum fun i hi => hd _ (hE.1 i hi).1 _ (hE.1 i hi).2
    _ = C * ∑ i ∈ Finset.range E.1, dist (ψ (E.2 i).1) (ψ (E.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1.le hC
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

/-- An AC real function with an a.e. derivative is the primitive of it. -/
lemma isPrim_of_ac {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval φ a b)
    (hd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt φ (φ' t) t) (hφ' : IntegrableOn φ' (Icc a b)) :
    IsPrim φ φ' a b := by
  refine ⟨hφ', fun s hs t ht => ?_⟩
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs ht
  have hac' := hac.mono hsub
  rw [← hac'.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, hna, hnb] with x hx h1 h2 hxI
  have hx' : x ∈ uIcc a b := hsub (uIoc_subset_uIcc hxI)
  rw [uIcc_of_le hab] at hx'
  exact (hx ⟨lt_of_le_of_ne hx'.1 (Ne.symm h1), lt_of_le_of_ne hx'.2 h2⟩).deriv

section bilin
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

lemma acOn_primNorm {f' : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f' (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, ‖f' r‖) a b := by
  have hI : IntervalIntegrable (fun r => ‖f' r‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hf.norm
  exact hI.absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)

lemma primNorm_sub {f' : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f' (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in a..t, ‖f' r‖) - ∫ r in a..s, ‖f' r‖ = ∫ r in s..t, ‖f' r‖ := by
  have hI : ∀ x ∈ Icc a b, IntervalIntegrable (fun r => ‖f' r‖) volume a x := by
    intro x hx
    refine IntegrableOn.intervalIntegrable (f := fun r => ‖f' r‖) ((hf.mono_set ?_).norm)
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  rw [intervalIntegral.integral_interval_sub_left (hI t ht) (hI s hs)]

/-- Product rule for primitives under a continuous bilinear map. -/
theorem IsPrim.bilin (B : X →L[ℝ] Y →L[ℝ] ℝ) {f f' : ℝ → X} {g g' : ℝ → Y} {a b : ℝ}
    (hab : a ≤ b) (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => B (f t) (g t)) (fun t => B (f' t) (g t) + B (f t) (g' t)) a b := by
  have hfc := hf.continuousOn
  have hgc := hg.continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf a ⟨le_rfl, hab⟩)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg a ⟨le_rfl, hab⟩)
  -- integrability of the derivative
  have hint : IntegrableOn (fun t => B (f' t) (g t) + B (f t) (g' t)) (Icc a b) := by
    have m1 : AEStronglyMeasurable (fun t => B (f' t) (g t)) (volume.restrict (Icc a b)) :=
      B.continuous₂.comp_aestronglyMeasurable₂ hf.1.aestronglyMeasurable
        (hgc.aestronglyMeasurable measurableSet_Icc)
    have m2 : AEStronglyMeasurable (fun t => B (f t) (g' t)) (volume.restrict (Icc a b)) :=
      B.continuous₂.comp_aestronglyMeasurable₂ (hfc.aestronglyMeasurable measurableSet_Icc)
        hg.1.aestronglyMeasurable
    refine Integrable.add ?_ ?_
    · refine (hf.1.norm.const_mul (‖B‖ * Cg)).mono' m1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc ‖B (f' t) (g t)‖ ≤ ‖B (f' t)‖ * ‖g t‖ := (B (f' t)).le_opNorm _
        _ ≤ ‖B‖ * ‖f' t‖ * Cg := mul_le_mul (B.le_opNorm _) (hCg t ht) (norm_nonneg _)
            (by positivity)
        _ = ‖B‖ * Cg * ‖f' t‖ := by ring
    · refine (hg.1.norm.const_mul (‖B‖ * Cf)).mono' m2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc ‖B (f t) (g' t)‖ ≤ ‖B (f t)‖ * ‖g' t‖ := (B (f t)).le_opNorm _
        _ ≤ ‖B‖ * ‖f t‖ * ‖g' t‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖B‖ * Cf * ‖g' t‖ := by gcongr; exact hCf t ht
  refine isPrim_of_ac hab ?_ ?_ hint
  · -- absolute continuity by domination
    set ψ : ℝ → ℝ := fun t => (∫ r in a..t, ‖f' r‖) + ∫ r in a..t, ‖g' r‖
    have hψ : AbsolutelyContinuousOnInterval ψ a b :=
      (acOn_primNorm hab hf.1).add (acOn_primNorm hab hg.1)
    refine ac_of_dominated (C := ‖B‖ * (Cf + Cg)) (by positivity) hψ ?_
    rw [uIcc_of_le hab]
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        dist (B (f s) (g s)) (B (f t) (g t)) ≤ ‖B‖ * (Cf + Cg) * dist (ψ s) (ψ t) := by
      intro s hs t ht hst
      have e1 := hf.norm_sub_le hs ht hst
      have e2 := hg.norm_sub_le hs ht hst
      have hψst : ψ t - ψ s = (∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖ := by
        simp only [ψ]
        rw [← primNorm_sub hab hf.1 hs ht, ← primNorm_sub hab hg.1 hs ht]; ring
      have i1 : 0 ≤ ∫ r in s..t, ‖f' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have i2 : 0 ≤ ∫ r in s..t, ‖g' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have hdψ : dist (ψ s) (ψ t) = (∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), hψst]
      rw [hdψ, dist_eq_norm, Real.norm_eq_abs]
      have hsplit : B (f s) (g s) - B (f t) (g t) =
          B (f s - f t) (g s) + B (f t) (g s - g t) := by
        simp only [map_sub, sub_apply]; ring
      rw [hsplit]
      have b1 : |B (f s - f t) (g s)| ≤ ‖B‖ * ‖f t - f s‖ * Cg := by
        rw [← Real.norm_eq_abs]
        calc ‖B (f s - f t) (g s)‖ ≤ ‖B (f s - f t)‖ * ‖g s‖ := (B _).le_opNorm _
          _ ≤ ‖B‖ * ‖f s - f t‖ * Cg := mul_le_mul (B.le_opNorm _) (hCg s hs) (norm_nonneg _)
              (by positivity)
          _ = ‖B‖ * ‖f t - f s‖ * Cg := by rw [norm_sub_rev]
      have b2 : |B (f t) (g s - g t)| ≤ ‖B‖ * Cf * ‖g t - g s‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖B (f t) (g s - g t)‖ ≤ ‖B (f t)‖ * ‖g s - g t‖ := (B _).le_opNorm _
          _ ≤ ‖B‖ * ‖f t‖ * ‖g s - g t‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _)
              (norm_nonneg _)
          _ ≤ ‖B‖ * Cf * ‖g s - g t‖ := by gcongr; exact hCf t ht
          _ = ‖B‖ * Cf * ‖g t - g s‖ := by rw [norm_sub_rev]
      have hB := norm_nonneg B
      calc |B (f s - f t) (g s) + B (f t) (g s - g t)|
          ≤ |B (f s - f t) (g s)| + |B (f t) (g s - g t)| := abs_add_le _ _
        _ ≤ ‖B‖ * ‖f t - f s‖ * Cg + ‖B‖ * Cf * ‖g t - g s‖ := add_le_add b1 b2
        _ ≤ ‖B‖ * (∫ r in s..t, ‖f' r‖) * Cg + ‖B‖ * Cf * (∫ r in s..t, ‖g' r‖) := by
            gcongr
        _ ≤ ‖B‖ * (Cf + Cg) * ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
            nlinarith [mul_nonneg hB i1, mul_nonneg hB i2, mul_nonneg (mul_nonneg hB i1) hCf0,
              mul_nonneg (mul_nonneg hB i2) hCg0]
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s hs t ht hst
    · rw [dist_comm, dist_comm (ψ s)]; exact key t ht s hs hst
  · filter_upwards [hf.hasDerivAt_ae, hg.hasDerivAt_ae] with t h1 h2 ht
    have := ((B.hasFDerivAt.comp_hasDerivAt t (h1 ht))).clm_apply (h2 ht)
    simpa [add_comm] using this

end bilin

/-! ## Carathéodory measurability -/

section cara
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma measurable_cara (B : ℝ → V →L[ℝ] W →L[ℝ] ℝ) (hB : ∀ x y, Measurable (fun t => B t x y))
    {f : ℝ → V} {g : ℝ → W} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    Measurable (fun t => B t (f t) (g t)) := by
  have hn : ∀ n, Measurable (fun t => B t ((hf.approx n).pair (hg.approx n) t).1
      ((hf.approx n).pair (hg.approx n) t).2) := fun n =>
    SimpleFunc.measurable_bind ((hf.approx n).pair (hg.approx n)) (fun p t => B t p.1 p.2)
      (fun p => hB p.1 p.2)
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun t => ?_)
  simp only [SimpleFunc.pair_apply]
  have h1 := hf.tendsto_approx t
  have h2 := hg.tendsto_approx t
  exact ((B t).continuous₂.tendsto (f t, g t)).comp (h1.prodMk_nhds h2)

lemma aesm_cara (B : ℝ → V →L[ℝ] W →L[ℝ] ℝ) (hB : ∀ x y, Measurable (fun t => B t x y))
    {μ : Measure ℝ} {f : ℝ → V} {g : ℝ → W} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun t => B t (f t) (g t)) μ := by
  have h := (measurable_cara B hB hf.stronglyMeasurable_mk hg.stronglyMeasurable_mk).aestronglyMeasurable
    (μ := μ)
  refine h.congr ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with t h1 h2
  rw [h1, h2]

end cara

/-! ## Time-dependent forms -/

section form
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T M : ℝ} (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ)

lemma form_lip (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : V) :
    |A t x y - A s x y| ≤ M * |t - s| * ‖x‖ * ‖y‖ := by
  rw [hftc x y s hs t ht, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun r => A' r x y) (C := M * ‖x‖ * ‖y‖) (fun r hr => by
      rw [Real.norm_eq_abs]
      refine hA'M r ?_ x y
      rcases le_total s t with hst | hst
      · rw [uIoc_of_le hst] at hr; exact ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      · rw [uIoc_of_ge hst] at hr; exact ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩)
  calc _ ≤ M * ‖x‖ * ‖y‖ * |t - s| := h
    _ = M * |t - s| * ‖x‖ * ‖y‖ := by ring

/-- The bilinear bound for differences: `|(A t - A s)(x, y)| ≤ M |t-s| ‖x‖ ‖y‖`, uniform. -/
lemma form_lip_cont (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : ContinuousOn (fun t => A t x y) (Icc 0 T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1)), by positivity, fun s hs hst => ?_⟩
  rw [Real.dist_eq]
  have h := form_lip A A' hA'M hftc ht hs x y
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  have e1 : |s - t| < ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1)) := by rwa [Real.dist_eq] at hst
  have e2 : M * |s - t| * ‖x‖ * ‖y‖ ≤ (|M| + 1) * (‖x‖ * ‖y‖ + 1) * |s - t| := by
    have : M ≤ |M| + 1 := (le_abs_self M).trans (by linarith)
    have hst0 := abs_nonneg (s - t)
    nlinarith [mul_nonneg hst0 hxy, mul_nonneg (abs_nonneg M) hst0, mul_nonneg (mul_nonneg (abs_nonneg M) hst0) hxy]
  calc |A s x y - A t x y| ≤ M * |s - t| * ‖x‖ * ‖y‖ := h
    _ ≤ (|M| + 1) * (‖x‖ * ‖y‖ + 1) * |s - t| := e2
    _ < (|M| + 1) * (‖x‖ * ‖y‖ + 1) * (ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1))) := by gcongr
    _ = ε := by field_simp

lemma form_sub_bilin (B C : V →L[ℝ] V →L[ℝ] ℝ) (x y x' y' : V) :
    (B x y - C x y) - (B x' y' - C x' y') =
      (B (x - x') y - C (x - x') y) + (B x' (y - y') - C x' (y - y')) := by
  simp only [map_sub, sub_apply]; ring

lemma form_isPrim (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : IsPrim (fun t => A t x y) (fun t => A' t x y) 0 T := by
  refine ⟨?_, hftc x y⟩
  refine Measure.integrableOn_of_bounded (M := M * ‖x‖ * ‖y‖) (by simp)
    (hmeas x y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]; exact hA'M t ht x y

lemma form_deriv_ae [TopologicalSpace.SeparableSpace V]
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y) :
    ∀ᵐ t, t ∈ Ioo 0 T → ∀ x y, HasDerivAt (fun s => A s x y) (A' t x y) t := by
  rcases le_or_gt T 0 with hT | hT
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hT)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have hD : ∀ᵐ t, ∀ x ∈ D, ∀ y ∈ D, t ∈ Ioo 0 T → HasDerivAt (fun s => A s x y) (A' t x y) t := by
    rw [ae_ball_iff hDc]; intro x hx; rw [ae_ball_iff hDc]; intro y hy
    exact (form_isPrim A A' hT.le hA'M hmeas hftc x y).hasDerivAt_ae
  filter_upwards [hD] with t ht htI x y
  have htI' : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  set κ0 := 3 * (|M| + 1) * (‖x‖ + ‖y‖ + 2) with hκ0
  have hκ0p : 0 < κ0 := by positivity
  set η := min 1 (ε / κ0) with hη
  have hηp : 0 < η := lt_min one_pos (div_pos hε hκ0p)
  obtain ⟨x', hx'D, hxx'⟩ : ∃ x' ∈ D, dist x x' < η := hDd.exists_dist_lt x hηp
  obtain ⟨y', hy'D, hyy'⟩ : ∃ y' ∈ D, dist y y' < η := hDd.exists_dist_lt y hηp
  rw [dist_eq_norm] at hxx' hyy'
  have hx'n : ‖x'‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' x' x
    have h2 : ‖x' - x‖ < 1 := by rw [norm_sub_rev]; exact hxx'.trans_le (min_le_left _ _)
    linarith [norm_sub_rev x' x]
  set κ := |M| * (η * ‖y‖ + (‖x‖ + 1) * η) with hκ
  have hκε : κ < ε / 3 := by
    have h1 : η ≤ ε / κ0 := min_le_right _ _
    have h2 : κ ≤ |M| * (ε / κ0) * (‖y‖ + ‖x‖ + 1) := by
      rw [hκ]; have := abs_nonneg M
      have : η * ‖y‖ + (‖x‖ + 1) * η = η * (‖y‖ + ‖x‖ + 1) := by ring
      rw [this, ← mul_assoc]; gcongr
    have h3 : |M| * (ε / κ0) * (‖y‖ + ‖x‖ + 1) < ε / 3 := by
      rw [hκ0]
      have hM1 : |M| < |M| + 1 := by linarith
      have hxy : ‖y‖ + ‖x‖ + 1 < ‖x‖ + ‖y‖ + 2 := by linarith
      rw [show |M| * (ε / (3 * (|M| + 1) * (‖x‖ + ‖y‖ + 2))) * (‖y‖ + ‖x‖ + 1)
          = (ε / 3) * (|M| * (‖y‖ + ‖x‖ + 1) / ((|M| + 1) * (‖x‖ + ‖y‖ + 2))) by
            field_simp]
      have : |M| * (‖y‖ + ‖x‖ + 1) / ((|M| + 1) * (‖x‖ + ‖y‖ + 2)) < 1 := by
        rw [div_lt_one (by positivity)]
        have := abs_nonneg M
        nlinarith [norm_nonneg x, norm_nonneg y]
      nlinarith
    linarith
  -- the middle term
  have hmid := ht x' hx'D y' hy'D htI
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds] at hmid
  have hev := hmid (ε / 3) (by positivity)
  have hnear : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc 0 T :=
    nhdsWithin_le_nhds (Icc_mem_nhds htI.1 htI.2)
  filter_upwards [hev, hnear, self_mem_nhdsWithin] with s hs1 hs2 hs3
  rw [Real.dist_eq] at hs1 ⊢
  simp only [slope_def_field] at hs1 ⊢
  have hst : s - t ≠ 0 := sub_ne_zero.2 hs3
  -- difference of slopes
  have hdiff : |(A s x y - A t x y) / (s - t) - (A s x' y' - A t x' y') / (s - t)| ≤ κ := by
    rw [← sub_div, form_sub_bilin, abs_div]
    rw [div_le_iff₀ (abs_pos.2 hst)]
    have e1 := form_lip A A' hA'M hftc htI' hs2 (x - x') y
    have e2 := form_lip A A' hA'M hftc htI' hs2 x' (y - y')
    have hMa : M ≤ |M| := le_abs_self M
    have hsa := abs_nonneg (s - t)
    calc |A s (x - x') y - A t (x - x') y + (A s x' (y - y') - A t x' (y - y'))|
        ≤ |A s (x - x') y - A t (x - x') y| + |A s x' (y - y') - A t x' (y - y')| := abs_add_le _ _
      _ ≤ M * |s - t| * ‖x - x'‖ * ‖y‖ + M * |s - t| * ‖x'‖ * ‖y - y'‖ := add_le_add e1 e2
      _ ≤ |M| * |s - t| * η * ‖y‖ + |M| * |s - t| * (‖x‖ + 1) * η := by
          have h1 : M * |s - t| ≤ |M| * |s - t| := mul_le_mul_of_nonneg_right hMa hsa
          have h2 : 0 ≤ |M| * |s - t| := by positivity
          gcongr
      _ = κ * |s - t| := by rw [hκ]; ring
  have hA't : |A' t x' y' - A' t x y| ≤ κ := by
    have e : A' t x' y' - A' t x y = -(A' t (x - x') y + A' t x' (y - y')) := by
      simp only [map_sub, sub_apply]; ring
    rw [e, abs_neg]
    have e1 := hA'M t htI' (x - x') y
    have e2 := hA'M t htI' x' (y - y')
    have hMa : M ≤ |M| := le_abs_self M
    calc |A' t (x - x') y + A' t x' (y - y')| ≤ |A' t (x - x') y| + |A' t x' (y - y')| :=
          abs_add_le _ _
      _ ≤ M * ‖x - x'‖ * ‖y‖ + M * ‖x'‖ * ‖y - y'‖ := add_le_add e1 e2
      _ ≤ |M| * η * ‖y‖ + |M| * (‖x‖ + 1) * η := by gcongr
      _ = κ := by rw [hκ]; ring
  have := abs_sub_le ((A s x y - A t x y) / (s - t)) ((A s x' y' - A t x' y') / (s - t)) (A' t x y)
  have := abs_sub_le ((A s x' y' - A t x' y') / (s - t)) (A' t x' y') (A' t x y)
  linarith

/-- The form clamped to `[0, T]`: continuous in time everywhere, equal to `A` on `[0, T]`. -/
noncomputable def clampF (hT : 0 ≤ T) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := A (projIcc 0 T hT t)

lemma clampF_eq (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) : clampF A hT t = A t := by
  simp [clampF, projIcc_of_mem hT ht]

lemma clampF_meas (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : Measurable (fun t => clampF A hT t x y) := by
  have hc := form_lip_cont A A' hA'M hftc x y
  have : Continuous (fun t => clampF A hT t x y) := by
    simp only [clampF]
    exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => Subtype.mem _)
  exact this.measurable

/-- `t ↦ A t (f t) (g t)` is a.e.-strongly measurable on subsets of `[0, T]`. -/
lemma form_aesm (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {S : Set ℝ} (hS : MeasurableSet S) (hST : S ⊆ Icc 0 T) {f g : ℝ → V}
    (hf : AEStronglyMeasurable f (volume.restrict S)) (hg : AEStronglyMeasurable g (volume.restrict S)) :
    AEStronglyMeasurable (fun t => A t (f t) (g t)) (volume.restrict S) := by
  have h := aesm_cara (clampF A hT) (clampF_meas A A' hT hA'M hftc) hf hg
  refine h.congr ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [clampF_eq A hT (hST ht)]

set_option maxHeartbeats 1000000 in
/-- Product rule for a time-dependent form. -/
theorem IsPrim.form [TopologicalSpace.SeparableSpace V]
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T) {f f' g g' : ℝ → V}
    (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => A t (f t) (g t))
      (fun t => A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t)) a b := by
  have hT : 0 ≤ T := (hsub ⟨le_rfl, hab⟩).1.trans (hab.trans (hsub ⟨hab, le_rfl⟩).2)
  have hfc := hf.continuousOn
  have hgc := hg.continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf a ⟨le_rfl, hab⟩)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg a ⟨le_rfl, hab⟩)
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hAM' : ∀ t ∈ Icc a b, ∀ x y, |A t x y| ≤ |M| * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hAM t (hsub ht) x y).trans (by gcongr; exact le_abs_self M)
  have hA'M' : ∀ t ∈ Icc a b, ∀ x y, |A' t x y| ≤ |M| * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hA'M t (hsub ht) x y).trans (by gcongr; exact le_abs_self M)
  have hfm : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
    hfc.aestronglyMeasurable measurableSet_Icc
  have hgm : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
    hgc.aestronglyMeasurable measurableSet_Icc
  -- integrability of the derivative
  have hint : IntegrableOn (fun t => A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t))
      (Icc a b) := by
    have m0 : AEStronglyMeasurable (fun t => A' t (f t) (g t)) (volume.restrict (Icc a b)) :=
      aesm_cara A' hmeas hfm hgm
    have m1 := form_aesm A A' hT hA'M hftc measurableSet_Icc hsub hf.1.aestronglyMeasurable hgm
    have m2 := form_aesm A A' hT hA'M hftc measurableSet_Icc hsub hfm hg.1.aestronglyMeasurable
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · refine (integrable_const (|M| * Cf * Cg)).mono' m0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hA'M' t ht _ _).trans ?_
      gcongr
      · exact hCf t ht
      · exact hCg t ht
    · refine (hf.1.norm.const_mul (|M| * Cg)).mono' m1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hAM' t ht _ _).trans ?_
      have := hCg t ht
      calc |M| * ‖f' t‖ * ‖g t‖ ≤ |M| * ‖f' t‖ * Cg := by gcongr
        _ = |M| * Cg * ‖f' t‖ := by ring
    · refine (hg.1.norm.const_mul (|M| * Cf)).mono' m2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hAM' t ht _ _).trans ?_
      have := hCf t ht
      calc |M| * ‖f t‖ * ‖g' t‖ ≤ |M| * Cf * ‖g' t‖ := by gcongr
        _ = |M| * Cf * ‖g' t‖ := rfl
  refine isPrim_of_ac hab ?_ ?_ hint
  · set ψ : ℝ → ℝ := fun t => t + ((∫ r in a..t, ‖f' r‖) + ∫ r in a..t, ‖g' r‖)
    have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) a b :=
      (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hψ : AbsolutelyContinuousOnInterval ψ a b :=
      hid.add ((acOn_primNorm hab hf.1).add (acOn_primNorm hab hg.1))
    refine ac_of_dominated (C := |M| * (Cf * Cg + Cf + Cg)) (by positivity) hψ ?_
    rw [uIcc_of_le hab]
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        dist (A s (f s) (g s)) (A t (f t) (g t)) ≤ |M| * (Cf * Cg + Cf + Cg) * dist (ψ s) (ψ t) := by
      intro s hs t ht hst
      have e1 := hf.norm_sub_le hs ht hst
      have e2 := hg.norm_sub_le hs ht hst
      have i1 : 0 ≤ ∫ r in s..t, ‖f' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have i2 : 0 ≤ ∫ r in s..t, ‖g' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have hψst : ψ t - ψ s = (t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
        simp only [ψ]
        rw [← primNorm_sub hab hf.1 hs ht, ← primNorm_sub hab hg.1 hs ht]; ring
      have hdψ : dist (ψ s) (ψ t) = (t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), hψst]
      rw [hdψ, dist_eq_norm, Real.norm_eq_abs]
      have hsplit : A s (f s) (g s) - A t (f t) (g t) =
          (A s (f s) (g s) - A t (f s) (g s)) + (A t (f s - f t) (g s) + A t (f t) (g s - g t)) := by
        simp only [map_sub, sub_apply]; ring
      rw [hsplit]
      have b0 : |A s (f s) (g s) - A t (f s) (g s)| ≤ |M| * (t - s) * Cf * Cg := by
        have := form_lip A A' hA'M hftc (hsub ht) (hsub hs) (f s) (g s)
        refine this.trans ?_
        have hts : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hts]
        have hMa : M ≤ |M| := le_abs_self M
        have hfs := hCf s hs; have hgs := hCg s hs
        have h0 : 0 ≤ t - s := by linarith
        calc M * (t - s) * ‖f s‖ * ‖g s‖ ≤ |M| * (t - s) * ‖f s‖ * ‖g s‖ := by gcongr
          _ ≤ |M| * (t - s) * Cf * Cg := by gcongr
      have b1 : |A t (f s - f t) (g s)| ≤ |M| * (∫ r in s..t, ‖f' r‖) * Cg := by
        refine (hAM' t ht _ _).trans ?_
        rw [norm_sub_rev]
        gcongr
        exact hCg s hs
      have b2 : |A t (f t) (g s - g t)| ≤ |M| * Cf * (∫ r in s..t, ‖g' r‖) := by
        refine (hAM' t ht _ _).trans ?_
        rw [norm_sub_rev]
        gcongr
        exact hCf t ht
      have h0 : 0 ≤ t - s := by linarith
      calc |A s (f s) (g s) - A t (f s) (g s) + (A t (f s - f t) (g s) + A t (f t) (g s - g t))|
          ≤ |A s (f s) (g s) - A t (f s) (g s)| + (|A t (f s - f t) (g s)| + |A t (f t) (g s - g t)|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ |M| * (t - s) * Cf * Cg + (|M| * (∫ r in s..t, ‖f' r‖) * Cg +
              |M| * Cf * (∫ r in s..t, ‖g' r‖)) := add_le_add b0 (add_le_add b1 b2)
        _ ≤ |M| * (Cf * Cg + Cf + Cg) * ((t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖)) := by
            have := mul_nonneg hM0 h0
            nlinarith [mul_nonneg (mul_nonneg hM0 i1) hCg0, mul_nonneg (mul_nonneg hM0 i2) hCf0,
              mul_nonneg (mul_nonneg hM0 i1) hCf0, mul_nonneg (mul_nonneg hM0 i2) hCg0,
              mul_nonneg (mul_nonneg hM0 h0) hCf0, mul_nonneg (mul_nonneg hM0 h0) hCg0,
              mul_nonneg (mul_nonneg hM0 i1) (mul_nonneg hCf0 hCg0),
              mul_nonneg (mul_nonneg hM0 h0) (mul_nonneg hCf0 hCg0), mul_nonneg hM0 i1,
              mul_nonneg hM0 i2]
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s hs t ht hst
    · rw [dist_comm, dist_comm (ψ s)]; exact key t ht s hs hst
  · have hsubIoo : Ioo a b ⊆ Ioo 0 T := fun t ht =>
      ⟨(hsub ⟨le_rfl, hab⟩).1.trans_lt ht.1, ht.2.trans_le (hsub ⟨hab, le_rfl⟩).2⟩
    filter_upwards [hf.hasDerivAt_ae, hg.hasDerivAt_ae,
      form_deriv_ae A A' hA'M hmeas hftc] with t h1 h2 h3 ht
    have hf1 := h1 ht
    have hg1 := h2 ht
    have hA1 := h3 (hsubIoo ht)
    have htI : t ∈ Icc 0 T := hsub (Ioo_subset_Icc_self ht)
    -- second part: fixed form
    have hB : HasDerivAt (fun s => A t (f s) (g s)) (A t (f' t) (g t) + A t (f t) (g' t)) t := by
      have := (((A t).hasFDerivAt.comp_hasDerivAt t hf1)).clm_apply hg1
      simpa [add_comm] using this
    -- first part
    have hC : HasDerivAt (fun s => A s (f s) (g s) - A t (f s) (g s)) (A' t (f t) (g t)) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hlim1 : Tendsto (fun s => slope (fun s => A s (f t) (g t)) t s) (𝓝[≠] t)
          (𝓝 (A' t (f t) (g t))) := (hA1 (f t) (g t)).tendsto_slope
      have hfcont : ContinuousAt f t := hf1.continuousAt
      have hgcont : ContinuousAt g t := hg1.continuousAt
      have hsmall : Tendsto (fun s => slope (fun s => A s (f s) (g s) - A t (f s) (g s)) t s -
          slope (fun s => A s (f t) (g t)) t s) (𝓝[≠] t) (𝓝 0) := by
        -- bound by |M| (‖f s - f t‖ ‖g s‖ + ‖f t‖ ‖g s - g t‖)
        have hb : Tendsto (fun s => |M| * (‖f s - f t‖ * ‖g s‖ + ‖f t‖ * ‖g s - g t‖)) (𝓝[≠] t)
            (𝓝 0) := by
          have e1 : Tendsto (fun s => ‖f s - f t‖) (𝓝 t) (𝓝 0) := by
            have := (hfcont.sub_const (f t)).norm; simpa using this
          have e2 : Tendsto (fun s => ‖g s - g t‖) (𝓝 t) (𝓝 0) := by
            have := (hgcont.sub_const (g t)).norm; simpa using this
          have e3 : Tendsto (fun s => ‖g s‖) (𝓝 t) (𝓝 ‖g t‖) := hgcont.norm
          have := ((e1.mul e3).add ((tendsto_const_nhds (x := ‖f t‖)).mul e2)).const_mul |M|
          simp only [zero_mul, mul_zero, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hb
        have hnear : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc 0 T :=
          nhdsWithin_le_nhds (Icc_mem_nhds (hsubIoo ht).1 (hsubIoo ht).2)
        filter_upwards [hnear, self_mem_nhdsWithin] with s hs hst
        have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
        simp only [slope_def_field, Real.norm_eq_abs]
        rw [show (A s (f s) (g s) - A t (f s) (g s) - (A t (f t) (g t) - A t (f t) (g t))) / (s - t) -
            (A s (f t) (g t) - A t (f t) (g t)) / (s - t) =
            ((A s (f s) (g s) - A t (f s) (g s)) - (A s (f t) (g t) - A t (f t) (g t))) / (s - t) by
            ring]
        rw [form_sub_bilin, abs_div, div_le_iff₀ (abs_pos.2 hst')]
        have e1 := form_lip A A' hA'M hftc htI hs (f s - f t) (g s)
        have e2 := form_lip A A' hA'M hftc htI hs (f t) (g s - g t)
        have hMa : M ≤ |M| := le_abs_self M
        have hsa := abs_nonneg (s - t)
        calc |A s (f s - f t) (g s) - A t (f s - f t) (g s) + (A s (f t) (g s - g t) - A t (f t) (g s - g t))|
            ≤ |A s (f s - f t) (g s) - A t (f s - f t) (g s)| +
              |A s (f t) (g s - g t) - A t (f t) (g s - g t)| := abs_add_le _ _
          _ ≤ M * |s - t| * ‖f s - f t‖ * ‖g s‖ + M * |s - t| * ‖f t‖ * ‖g s - g t‖ :=
              add_le_add e1 e2
          _ ≤ |M| * |s - t| * ‖f s - f t‖ * ‖g s‖ + |M| * |s - t| * ‖f t‖ * ‖g s - g t‖ := by
              gcongr
          _ = |M| * (‖f s - f t‖ * ‖g s‖ + ‖f t‖ * ‖g s - g t‖) * |s - t| := by ring
      have := hlim1.add hsmall
      simp only [add_zero, add_sub_cancel] at this
      exact this
    have := hC.add hB
    rw [show A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t) =
      A' t (f t) (g t) + (A t (f' t) (g t) + A t (f t) (g' t)) by ring]
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp

end form

end HypW

-- ===== Stek =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

lemma eLpNorm_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume) (ρ : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun t => f (t + ρ)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume ρ)

lemma memLp_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (ρ : ℝ) : MemLp (fun t => f (t + ρ)) p volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume ρ)

/-- Translation is continuous in `L²` for compactly supported continuous functions. -/
lemma trans_small_cs {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hgs : HasCompactSupport g)
    (hgc : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), eLpNorm (fun t => g (t + ρ) - g t) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨R0, hR0⟩ := hgs.isCompact.isBounded.subset_closedBall (0:ℝ)
  set R : ℝ := |R0| + 1 with hR
  have hRpos : 0 < R := by positivity
  have hsub : tsupport g ⊆ Icc (-R) R := by
    intro x hx
    have := hR0 hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have h1 : R0 ≤ |R0| := le_abs_self _
    have h2 : -|R0| ≤ R0 := neg_abs_le _
    have := abs_le.1 this
    constructor <;> linarith [this.1, this.2]
  have hK : (volume (Icc (-(R+1)) (R+1))) = ENNReal.ofReal (2 * R + 2) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hsqpos : 0 < Real.sqrt (2 * R + 2) := Real.sqrt_pos.2 (by positivity)
  set η : ℝ := ε / Real.sqrt (2 * R + 2) with hη
  have hηpos : 0 < η := div_pos hε hsqpos
  have huc := hgs.uniformContinuous_of_continuous hgc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc η hηpos
  have hev : ∀ᶠ ρ in 𝓝 (0:ℝ), |ρ| < min δ 1 := by
    have : Metric.ball (0:ℝ) (min δ 1) ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (lt_min hδ one_pos)
    filter_upwards [this] with ρ hρ
    simpa [Real.dist_eq] using hρ
  filter_upwards [hev] with ρ hρ
  have hρδ : |ρ| < δ := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ1 : |ρ| < 1 := lt_of_lt_of_le hρ (min_le_right _ _)
  have hsupp : Function.support (fun t => g (t + ρ) - g t) ⊆ Icc (-(R+1)) (R+1) := by
    intro t ht
    by_contra hnot
    apply ht
    simp only
    have h1 : g t = 0 := by
      by_contra h
      have : t ∈ tsupport g := subset_tsupport _ h
      have := hsub this
      apply hnot
      constructor <;> linarith [this.1, this.2]
    have h2 : g (t + ρ) = 0 := by
      by_contra h
      have : t + ρ ∈ tsupport g := subset_tsupport _ h
      have h3 := hsub this
      have h4 := abs_lt.1 hρ1
      apply hnot
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    rw [h1, h2, sub_zero]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  have hbd : ∀ᵐ t ∂(volume.restrict (Icc (-(R+1)) (R+1))), ‖g (t + ρ) - g t‖ ≤ η := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := hδ' (a := t + ρ) (b := t) (by rw [Real.dist_eq]; simpa using hρδ)
    rw [dist_eq_norm] at this
    exact this.le
  refine (eLpNorm_le_of_ae_bound hbd).trans ?_
  rw [Measure.restrict_apply_univ, hK]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [show (2:ℝ)⁻¹ = (2:ℝ)⁻¹ from rfl]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (2:ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact (by rw [hη]; field_simp : Real.sqrt (2 * R + 2) * η = ε).le

/-- Continuity of translation in `L²(ℝ; E)`. -/
lemma trans_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (hF : MemLp F 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), eLpNorm (fun t => F (t + ρ) - F t) 2 volume ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hgs, hgF, hgc, hgm⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.2 hε3).ne'
  filter_upwards [trans_small_cs hgs hgc hε3] with ρ hρ
  have e1 : (fun t => F (t + ρ) - F t) =
      fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t) + (g - F) t := by
    funext t; simp only [Pi.sub_apply]; abel
  have hFg : MemLp (F - g) 2 volume := hF.sub hgm
  have hgF' : MemLp (g - F) 2 volume := hgm.sub hF
  have m1 : MemLp (fun t => (F - g) (t + ρ)) 2 volume := memLp_shift hFg ρ
  have m2 : MemLp (fun t => g (t + ρ) - g t) 2 volume := (memLp_shift hgm ρ).sub hgm
  have n1 : eLpNorm (fun t => (F - g) (t + ρ)) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    rw [eLpNorm_shift hFg.1 ρ]; exact hgF
  have n3 : eLpNorm (g - F) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    rw [← eLpNorm_neg]; simpa using hgF
  rw [e1]
  calc eLpNorm (fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t) + (g - F) t) 2 volume
      ≤ eLpNorm (fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t)) 2 volume + eLpNorm (g - F) 2 volume :=
        eLpNorm_add_le (m1.1.add m2.1) hgF'.1 (by norm_num)
    _ ≤ (eLpNorm (fun t => (F - g) (t + ρ)) 2 volume + eLpNorm (fun t => g (t + ρ) - g t) 2 volume)
          + eLpNorm (g - F) 2 volume := by
        gcongr; exact eLpNorm_add_le m1.1 m2.1 (by norm_num)
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        congr 1; ring


section S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Steklov average. -/
noncomputable def stek (F : ℝ → E) (h t : ℝ) : E := h⁻¹ • ∫ r in t..t + h, F r

lemma stek_sub {F : ℝ → E} (hFi : Integrable F volume) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    stek F h t - F t = ∫ θ in (0:ℝ)..1, (F (t + θ * h) - F t) := by
  have hi0 : Integrable (fun θ => F (h * θ + t)) volume :=
    (hFi.comp_add_right t).comp_mul_left' hh
  have hi : IntervalIntegrable (fun θ => F (t + θ * h)) volume 0 1 := by
    have e : (fun θ => F (t + θ * h)) = fun θ => F (h * θ + t) := by
      funext θ; congr 1; ring
    rw [e]; exact hi0.intervalIntegrable
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
  have e : ∫ θ in (0:ℝ)..1, F (t + θ * h) = h⁻¹ • ∫ r in t..t + h, F r := by
    have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) F hh t
    simp only [mul_zero, zero_add, mul_one] at this
    rw [add_comm h t] at this
    rw [← this]
    congr 1; funext θ; congr 1; ring
  rw [e, intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

lemma avg_eLpNorm_le {g : ℝ → ℝ → E} (hg : StronglyMeasurable (Function.uncurry g))
    {M : ℝ≥0∞} (hb : ∀ θ ∈ Ioc (0:ℝ) 1, eLpNorm (g θ) 2 volume ≤ M) :
    eLpNorm (fun t => ∫ θ in Ioc (0:ℝ) 1, g θ t) 2 volume ≤ M := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hpt : ∀ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ) ≤
      ∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ) := by
    intro t
    have hm : AEStronglyMeasurable (fun θ => g θ t) (volume.restrict (Ioc (0:ℝ) 1)) :=
      (hg.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (0:ℝ) 1))
      (fun θ => g θ t)
    have h2 := eLpNorm_le_eLpNorm_of_exponent_le (μ := volume.restrict (Ioc (0:ℝ) 1))
      (p := 1) (q := 2) (by norm_num) hm
    rw [eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    calc ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)
        ≤ ((∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ (2:ℝ) := by
          gcongr; exact h1.trans h2
      _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
  have hmeas : AEMeasurable (Function.uncurry fun (t θ : ℝ) => ‖g θ t‖ₑ ^ (2:ℝ))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    ((hg.comp_measurable measurable_swap).enorm.pow_const (2:ℝ)).aemeasurable
  have hsw := lintegral_lintegral_swap hmeas
  have hθ : ∀ θ ∈ Ioc (0:ℝ) 1, ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) ≤ M ^ (2:ℝ) := by
    intro θ hθ
    have := hb θ hθ
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at this
    simp only [ENNReal.toReal_ofNat] at this
    calc ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) = ((∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ (2:ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ M ^ (2:ℝ) := by gcongr
  have htot : ∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ) ≤ M ^ (2:ℝ) := by
    calc ∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)
        ≤ ∫⁻ t, ∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ) := lintegral_mono fun t => hpt t
      _ = ∫⁻ θ in Ioc (0:ℝ) 1, ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) := hsw
      _ ≤ ∫⁻ θ in Ioc (0:ℝ) 1, M ^ (2:ℝ) := setLIntegral_mono' measurableSet_Ioc hθ
      _ = M ^ (2:ℝ) := by simp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))
      ≤ (M ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by gcongr
    _ = M := by rw [← ENNReal.rpow_mul]; norm_num

/-- Steklov averages converge in `L²(ℝ; E)`. -/
theorem stek_tendsto {F : ℝ → E} (hF : MemLp F 2 volume) (hFm : StronglyMeasurable F)
    (hFi : Integrable F volume) :
    Tendsto (fun h => eLpNorm (fun t => stek F h t - F t) 2 volume) (𝓝[≠] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hts := trans_small hF hε'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hts
  have hev1 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ∈ Metric.ball (0:ℝ) δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
  have hev2 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hev1, hev2] with h hb hh0
  have e : (fun t => stek F h t - F t) = fun t => ∫ θ in Ioc (0:ℝ) 1, (F (t + θ * h) - F t) := by
    funext t; rw [stek_sub hFi hh0 t, intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  refine (avg_eLpNorm_le (g := fun θ t => F (t + θ * h) - F t) ?_ ?_).trans
    (ENNReal.ofReal_toReal hεt).le
  · exact ((hFm.comp_measurable (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 + p.1 * h)).sub
      (hFm.comp_measurable measurable_snd) :)
  · intro θ hθ
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right] at hb
    rw [dist_zero_right, norm_mul]
    calc ‖θ‖ * ‖h‖ ≤ 1 * ‖h‖ := by
          gcongr; rw [Real.norm_eq_abs, abs_of_pos hθ.1]; exact hθ.2
      _ < δ := by simpa using hb


lemma stek_isPrim {F : ℝ → E} (hFi : Integrable F volume) (h a b : ℝ) :
    IsPrim (stek F h) (fun r => h⁻¹ • (F (r + h) - F r)) a b := by
  have hsh : Integrable (fun r => F (r + h)) volume := hFi.comp_add_right h
  refine ⟨((hsh.sub hFi).smul h⁻¹).integrableOn, fun s _ t _ => ?_⟩
  have hI : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y => hFi.intervalIntegrable
  have hI2 : ∀ x y : ℝ, IntervalIntegrable (fun r => F (r + h)) volume x y :=
    fun x y => hsh.intervalIntegrable
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub (hI2 _ _) (hI _ _),
    intervalIntegral.integral_comp_add_right F h]
  simp only [stek]
  rw [← smul_sub]
  congr 1
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hI t s) (hI s (s + h))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hI t (s + h)) (hI (s + h) (t + h))
  have e3 := intervalIntegral.integral_symm (μ := volume) (f := F) s t
  rw [← e2, ← e1, e3]
  abel

end S

lemma ae_shift {P : ℝ → Prop} (hP : ∀ᵐ s, P s) (h : ℝ) : ∀ᵐ s, P (s + h) :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hP

section unif
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma stek_unif {Φ : ℝ → E} {T : ℝ} (hΦ : ContinuousOn Φ (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ t, uIcc t (t + h) ⊆ Icc 0 T →
      ‖stek Φ h t - Φ t‖ ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  refine ⟨δ, hδ, fun h hh hhδ t hsub => ?_⟩
  have htI : t ∈ Icc 0 T := hsub left_mem_uIcc
  have hint : IntervalIntegrable Φ volume t (t + h) :=
    (hΦ.mono hsub).intervalIntegrable
  have e : stek Φ h t - Φ t = h⁻¹ • ∫ r in t..t + h, (Φ r - Φ t) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      smul_sub, stek]
    congr 1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
  have hb : ‖∫ r in t..t + h, (Φ r - Φ t)‖ ≤ ε * |t + h - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hrI : r ∈ uIcc t (t + h) := uIoc_subset_uIcc hr
    rw [← dist_eq_norm]
    refine (hδ' r (hsub hrI) t htI ?_).le
    rw [Real.dist_eq]
    calc |r - t| ≤ |t + h - t| := abs_sub_left_of_mem_uIcc hrI
      _ = |h| := by rw [add_sub_cancel_left]
      _ < δ := hhδ
  rw [add_sub_cancel_left] at hb
  have hpos : 0 < |h| := abs_pos.2 hh
  calc |h|⁻¹ * ‖∫ r in t..t + h, (Φ r - Φ t)‖ ≤ |h|⁻¹ * (ε * |h|) := by gcongr
    _ = ε := by field_simp

end unif

/-- `(∫ₐᵇ g)² ≤ (b - a) ∫ₐᵇ g²`. -/
lemma sq_intervalIntegral_le' {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  set m := (∫ s in a..b, g s) / (b - a)
  have h0 : 0 ≤ ∫ s in a..b, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _)
  have e : ∫ s in a..b, (g s - m) ^ 2 =
      (∫ s in a..b, g s ^ 2) - 2 * m * (∫ s in a..b, g s) + (b - a) * m ^ 2 := by
    have : ∀ s, (g s - m) ^ 2 = g s ^ 2 - 2 * m * g s + m ^ 2 := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  rw [e] at h0
  have hba : 0 < b - a := by linarith
  have hm : m * (b - a) = ∫ s in a..b, g s := by simp only [m]; field_simp
  rw [← hm] at h0 ⊢
  nlinarith [h0]

end HypW

-- ===== ECCore =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section primops
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

lemma IsPrim.add {f f' g g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => f t + g t) (fun t => f' t + g' t) a b := by
  refine ⟨hf.1.add hg.1, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_add (hf.intervalIntegrable hs ht) (hg.intervalIntegrable hs ht),
    ← hf.2 s hs t ht, ← hg.2 s hs t ht, add_sub_add_comm]

lemma IsPrim.sub {f f' g g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => f t - g t) (fun t => f' t - g' t) a b := by
  refine ⟨hf.1.sub hg.1, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable hs ht) (hg.intervalIntegrable hs ht),
    ← hf.2 s hs t ht, ← hg.2 s hs t ht, sub_sub_sub_comm]

lemma IsPrim.const_smul {f f' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (c : ℝ) :
    IsPrim (fun t => c • f t) (fun t => c • f' t) a b := by
  refine ⟨hf.1.smul c, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_smul, ← hf.2 s hs t ht, smul_sub]

lemma IsPrim.congr_deriv {f f' g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b)
    (h : ∀ᵐ r ∂(volume.restrict (Icc a b)), f' r = g' r) : IsPrim f g' a b := by
  refine ⟨hf.1.congr h, fun s hs t ht => ?_⟩
  rw [hf.2 s hs t ht]
  refine intervalIntegral.integral_congr_ae ?_
  have h' : ∀ᵐ r, r ∈ Icc a b → f' r = g' r := (ae_restrict_iff' measurableSet_Icc).1 h
  filter_upwards [h'] with r hr hrI
  refine hr ?_
  have := uIoc_subset_uIcc hrI
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at this; exact ⟨hs.1.trans this.1, this.2.trans ht.2⟩
  · rw [uIcc_of_ge hst] at this; exact ⟨ht.1.trans this.1, this.2.trans hs.2⟩

end primops

section energy
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The embedding `ℋ → 𝒱'`. -/
noncomputable def jE (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ)

lemma jE_apply (ι : V →L[ℝ] H) (h : H) (v : V) : jE ι h v = inner ℝ h (ι v) := rfl

/-- The energy formula for a smoothed approximate solution. -/
theorem energy_formula (ι : V →L[ℝ] H) {T M : ℝ} (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T)
    {P p : ℝ → V} {π q G : ℝ → H} {Y DY : ℝ → StrongDual ℝ V}
    (hP : IsPrim P p a b) (hπ : IsPrim π q a b) (hY : IsPrim Y DY a b)
    (r1 : ∀ᵐ r ∂(volume.restrict (Icc a b)), ι (p r) = π r)
    (r2 : ∀ᵐ r ∂(volume.restrict (Icc a b)), jE ι (q r) = jE ι (G r) - Y r) :
    IntervalIntegrable (fun r => 2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
        2 * (DY r (P r) - A r (p r) (P r))) volume a b ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖π t‖ ^ 2 + A t (P t) (P t) =
        (‖π s‖ ^ 2 - A s (P s) (P s) + 2 * Y s (P s)) +
        (∫ r in s..t, (2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
          2 * (DY r (P r) - A r (p r) (P r)))) +
        2 * (A t (P t) (P t) - Y t (P t)) := by
  have h1 : IsPrim (fun t => innerSL ℝ (π t) (π t))
      (fun t => innerSL ℝ (q t) (π t) + innerSL ℝ (π t) (q t)) a b :=
    IsPrim.bilin (innerSL ℝ) hab hπ hπ
  have h2 := IsPrim.form A A' hAM hA'M hmeas hftc hab hsub hP hP
  have h3 : IsPrim (fun t => ContinuousLinearMap.id ℝ (StrongDual ℝ V) (Y t) (P t))
      (fun t => ContinuousLinearMap.id ℝ (StrongDual ℝ V) (DY t) (P t) +
        ContinuousLinearMap.id ℝ (StrongDual ℝ V) (Y t) (p t)) a b :=
    IsPrim.bilin (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hab hY hP
  have hΨ := (h1.sub h2).add (h3.const_smul 2)
  simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul] at hΨ
  set g : ℝ → ℝ := fun r => 2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
        2 * (DY r (P r) - A r (p r) (P r)) with hg
  have hcongr : ∀ᵐ r ∂(volume.restrict (Icc a b)),
      (inner ℝ (q r) (π r) + inner ℝ (π r) (q r) -
        (A' r (P r) (P r) + A r (p r) (P r) + A r (P r) (p r)) +
          2 * (DY r (P r) + Y r (p r))) = g r := by
    filter_upwards [r1, r2, ae_restrict_mem measurableSet_Icc] with r e1 e2 hr
    have hrT := hsub hr
    have e3 : inner ℝ (q r) (π r) = inner ℝ (G r) (π r) - Y r (p r) := by
      have := congrArg (fun L => L (p r)) e2
      simp only [jE_apply, sub_apply] at this
      rw [e1] at this
      exact this
    have e4 : A r (P r) (p r) = A r (p r) (P r) := hsymm r hrT _ _
    rw [real_inner_comm (q r) (π r), e3, e4, hg]
    ring
  have hΨ' := hΨ.congr_deriv hcongr
  refine ⟨hΨ'.intervalIntegrable ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩, fun s hs t ht => ?_⟩
  have := hΨ'.2 s hs t ht
  rw [← this]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Standing hypotheses on the time-dependent form. -/
structure FormHyp (T M : ℝ) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖
  hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖
  hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x
  hmeas : ∀ x y, Measurable (fun t => A' t x y)
  hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y

variable {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ}

lemma FormHyp.opNorm_le (hF : FormHyp T M A A') {t : ℝ} (ht : t ∈ Icc 0 T) (x : V) :
    ‖A t x‖ ≤ |M| * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    rw [Real.norm_eq_abs]
    exact (hF.hAM t ht x y).trans (by gcongr; exact le_abs_self M)

lemma FormHyp.diff_opNorm_le (hF : FormHyp T M A A') {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (x : V) : ‖A t x - A s x‖ ≤ |M| * |t - s| * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    rw [Real.norm_eq_abs, sub_apply]
    exact (form_lip A A' hF.hA'M hF.hftc hs ht x y).trans (by gcongr; exact le_abs_self M)

lemma FormHyp.clampF_cont (hF : FormHyp T M A A') (hT : 0 ≤ T) : Continuous (clampF A hT) := by
  have hL : LipschitzWith (Real.toNNReal |M|) (clampF A hT) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg M)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply]
    have h1 := hF.diff_opNorm_le (projIcc 0 T hT t).2 (projIcc 0 T hT s).2 x
    simp only [clampF]
    refine h1.trans ?_
    have h2 : |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| ≤ dist s t := by
      rw [← Real.dist_eq]
      have := (LipschitzWith.projIcc (a := (0:ℝ)) (b := T) hT).dist_le_mul s t
      simpa [Subtype.dist_eq] using this
    rw [abs_sub_comm] at h2
    calc |M| * |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| * ‖x‖
        ≤ |M| * dist s t * ‖x‖ := by
          gcongr
          rwa [abs_sub_comm]
      _ = |M| * dist s t * ‖x‖ := rfl
  exact hL.continuous

/-- `Λ t = A t (U t)` on `[0, T]`, `0` outside. -/
noncomputable def Lam (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (T : ℝ) (U : ℝ → V) : ℝ → StrongDual ℝ V :=
  fun t => (Icc 0 T).indicator (fun t => A t (U t)) t

lemma Lam_of_mem {U : ℝ → V} {t : ℝ} (ht : t ∈ Icc 0 T) : Lam A T U t = A t (U t) := by
  simp [Lam, ht]

lemma Lam_integrable (hF : FormHyp T M A A') (hT : 0 ≤ T) {U : ℝ → V} (hU : Integrable U volume) :
    Integrable (Lam A T U) volume := by
  have hg : Continuous (fun q : ℝ × V => clampF A hT q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := StrongDual ℝ V)).continuous.comp
      (((hF.clampF_cont hT).comp continuous_fst).prodMk continuous_snd)
  have hm : AEStronglyMeasurable (fun t => clampF A hT t (U t)) volume :=
    hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hU.1)
  have hm2 : AEStronglyMeasurable (Lam A T U) volume := by
    have : Lam A T U = (Icc 0 T).indicator (fun t => clampF A hT t (U t)) := by
      funext t
      by_cases ht : t ∈ Icc 0 T
      · simp [Lam, ht, clampF_eq A hT ht]
      · simp [Lam, ht]
    rw [this]; exact hm.indicator measurableSet_Icc
  refine (hU.norm.const_mul |M|).mono' hm2 (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc 0 T
  · rw [Lam_of_mem ht]; exact hF.opNorm_le ht _
  · simp [Lam, ht]; positivity

/-- The remainder `K = DY - A(p)` of the Steklov tuple. -/
lemma stek_K_eq {U : ℝ → V} {h r : ℝ} (hr : r ∈ Icc 0 T) (hrh : r + h ∈ Icc 0 T) (y : V) :
    (h⁻¹ • (Lam A T U (r + h) - Lam A T U r) - A r (h⁻¹ • (U (r + h) - U r))) y =
      h⁻¹ * (A (r + h) (U (r + h)) y - A r (U (r + h)) y) := by
  rw [Lam_of_mem hr, Lam_of_mem hrh]
  simp only [sub_apply, smul_apply, map_smul, map_sub, smul_eq_mul]
  ring

lemma stek_K_bound (hF : FormHyp T M A A') {U : ℝ → V} {h r : ℝ} (hh : h ≠ 0)
    (hr : r ∈ Icc 0 T) (hrh : r + h ∈ Icc 0 T) (y : V) :
    |(h⁻¹ • (Lam A T U (r + h) - Lam A T U r) - A r (h⁻¹ • (U (r + h) - U r))) y| ≤
      |M| * ‖U (r + h)‖ * ‖y‖ := by
  rw [stek_K_eq hr hrh, abs_mul, abs_inv]
  have := form_lip A A' hF.hA'M hF.hftc hr hrh (U (r + h)) y
  rw [add_sub_cancel_left] at this
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  calc |A (r + h) (U (r + h)) y - A r (U (r + h)) y| ≤ M * |h| * ‖U (r + h)‖ * ‖y‖ := this
    _ ≤ |M| * |h| * ‖U (r + h)‖ * ‖y‖ := by gcongr; exact le_abs_self M
    _ = |h| * (|M| * ‖U (r + h)‖ * ‖y‖) := by ring

/-- The commutator `C = A(P) - Y` of the Steklov tuple is small. -/
lemma stek_C_bound (hF : FormHyp T M A A') {U : ℝ → V} (hU : Integrable U volume) {h t : ℝ}
    (hh : h ≠ 0) (hsub : uIcc t (t + h) ⊆ Icc 0 T) (y : V) :
    |(A t (stek U h t) - stek (Lam A T U) h t) y| ≤
      |M| * ‖y‖ * ∫ r in Ι t (t + h), ‖U r‖ := by
  have hT : 0 ≤ T := (hsub left_mem_uIcc).1.trans (hsub left_mem_uIcc).2
  have htI : t ∈ Icc 0 T := hsub left_mem_uIcc
  have hUi : IntervalIntegrable U volume t (t + h) := hU.intervalIntegrable
  have hLi : IntervalIntegrable (Lam A T U) volume t (t + h) :=
    (Lam_integrable hF hT hU).intervalIntegrable
  have e1 : A t (stek U h t) y = h⁻¹ * ∫ r in t..t + h, A t (U r) y := by
    simp only [stek, map_smul, smul_apply, smul_eq_mul]
    congr 1
    rw [← (A t).intervalIntegral_comp_comm hUi]
    rw [ContinuousLinearMap.intervalIntegral_apply (((A t).integrable_comp hU).intervalIntegrable)]
  have e2 : stek (Lam A T U) h t y = h⁻¹ * ∫ r in t..t + h, Lam A T U r y := by
    simp only [stek, smul_apply, smul_eq_mul]
    congr 1
    exact ContinuousLinearMap.intervalIntegral_apply hLi y
  have hi1 : IntervalIntegrable (fun r => A t (U r) y) volume t (t + h) :=
    (((ContinuousLinearMap.apply ℝ ℝ y).comp (A t)).integrable_comp hU).intervalIntegrable
  have hi2 : IntervalIntegrable (fun r => Lam A T U r y) volume t (t + h) :=
    ((ContinuousLinearMap.apply ℝ ℝ y).integrable_comp (Lam_integrable hF hT hU)).intervalIntegrable
  rw [sub_apply, e1, e2, ← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul, abs_inv]
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  have hb : ∀ r ∈ Ι t (t + h), ‖A t (U r) y - Lam A T U r y‖ ≤ |M| * |h| * ‖y‖ * ‖U r‖ := by
    intro r hr
    have hrI : r ∈ Icc 0 T := hsub (uIoc_subset_uIcc hr)
    rw [Lam_of_mem hrI, Real.norm_eq_abs]
    have := form_lip A A' hF.hA'M hF.hftc hrI htI (U r) y
    refine this.trans ?_
    have hrt : |t - r| ≤ |h| := by
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hr)
      rw [add_sub_cancel_left] at this; rwa [abs_sub_comm] at this
    calc M * |t - r| * ‖U r‖ * ‖y‖ ≤ |M| * |h| * ‖U r‖ * ‖y‖ := by
          gcongr; exact le_abs_self M
      _ = |M| * |h| * ‖y‖ * ‖U r‖ := by ring
  calc |∫ r in t..t + h, (A t (U r) y - Lam A T U r y)|
      = ‖∫ r in t..t + h, (A t (U r) y - Lam A T U r y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Ι t (t + h), ‖A t (U r) y - Lam A T U r y‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in Ι t (t + h), |M| * |h| * ‖y‖ * ‖U r‖ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc hb
        · exact (hi1.sub hi2).def'.norm
        · exact (hU.norm.const_mul _).integrableOn
    _ = |h| * (|M| * ‖y‖ * ∫ r in Ι t (t + h), ‖U r‖) := by
        rw [integral_const_mul]; ring

end energy

end HypW

-- ===== ECWin =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section win
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing hypotheses on the (globally extended) solution. -/
structure SolHyp (ι : V →L[ℝ] H) (T : ℝ) (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (U : ℝ → V)
    (Vt : ℝ → H) (Z : ℝ → StrongDual ℝ V) (Fx : ℝ → H) (Ub : ℝ → H)
    (Wb : ℝ → StrongDual ℝ V) : Prop where
  hU2 : MemLp U 2 volume
  hUm : StronglyMeasurable U
  hUi : Integrable U volume
  hV2 : MemLp Vt 2 volume
  hVm : StronglyMeasurable Vt
  hVi : Integrable Vt volume
  hF2 : MemLp Fx 2 volume
  hFm : StronglyMeasurable Fx
  hFi : Integrable Fx volume
  hZi : Integrable Z volume
  hUb : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, Ub t - Ub s = ∫ r in s..t, Vt r
  hUbae : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), ι (U r) = Ub r
  hWb : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, Wb t - Wb s = ∫ r in s..t, Z r
  hWbae : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), jE ι (Vt r) = Wb r
  hZ : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), Z r = jE ι (Fx r) - A r (U r)

variable {ι : V →L[ℝ] H} {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {U : ℝ → V} {Vt : ℝ → H}
  {Z : ℝ → StrongDual ℝ V} {Fx : ℝ → H} {Ub : ℝ → H} {Wb : ℝ → StrongDual ℝ V}

/-- Points that are good together with their translates. -/
lemma ae_pair_good {P : ℝ → Prop} (hP : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), P r) (h : ℝ) :
    ∀ᵐ r, r ∈ Icc 0 T → r + h ∈ Icc 0 T → P r ∧ P (r + h) := by
  have h1 : ∀ᵐ r, r ∈ Ioo 0 T → P r := (ae_restrict_iff' measurableSet_Ioo).1 hP
  have h2 := ae_shift h1 h
  have hfin : ∀ᵐ r : ℝ, r ∉ ({0, T, -h, T - h} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (Set.Finite.measure_zero (by simp) volume)
  filter_upwards [h1, h2, hfin] with r hr1 hr2 hr3 hrI hrhI
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr3
  obtain ⟨n0, nT, nh, nTh⟩ := hr3
  refine ⟨hr1 ⟨lt_of_le_of_ne hrI.1 (Ne.symm n0), lt_of_le_of_ne hrI.2 nT⟩,
    hr2 ⟨lt_of_le_of_ne hrhI.1 ?_, lt_of_le_of_ne hrhI.2 ?_⟩⟩
  · intro e; apply nh; linarith
  · intro e; apply nTh; linarith

lemma tuple_rel1 (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b h : ℝ}
    (hadh : ∀ t ∈ Icc a b, uIcc t (t + h) ⊆ Icc 0 T) :
    ∀ᵐ r ∂(volume.restrict (Icc a b)), ι (h⁻¹ • (U (r + h) - U r)) = stek Vt h r := by
  have := ae_pair_good hS.hUbae h
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [this] with r hr hrab
  have hsub := hadh r hrab
  have hrI : r ∈ Icc 0 T := hsub left_mem_uIcc
  have hrhI : r + h ∈ Icc 0 T := hsub right_mem_uIcc
  obtain ⟨e1, e2⟩ := hr hrI hrhI
  rw [map_smul, map_sub, e1, e2, hS.hUb r hrI (r + h) hrhI]
  rfl

lemma tuple_rel2 (hF : FormHyp T M A A') (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b h : ℝ}
    (hadh : ∀ t ∈ Icc a b, uIcc t (t + h) ⊆ Icc 0 T) :
    ∀ᵐ r ∂(volume.restrict (Icc a b)),
      jE ι (h⁻¹ • (Vt (r + h) - Vt r)) = jE ι (stek Fx h r) - stek (Lam A T U) h r := by
  have := ae_pair_good hS.hWbae h
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [this] with r hr hrab
  have hsub := hadh r hrab
  have hrI : r ∈ Icc 0 T := hsub left_mem_uIcc
  have hrhI : r + h ∈ Icc 0 T := hsub right_mem_uIcc
  have hT : 0 ≤ T := hrI.1.trans hrI.2
  obtain ⟨e1, e2⟩ := hr hrI hrhI
  rw [map_smul, map_sub, e1, e2, hS.hWb r hrI (r + h) hrhI]
  have hLi := Lam_integrable hF hT hS.hUi
  have hint : ∫ s in r..r + h, Z s = ∫ s in r..r + h, (jE ι (Fx s) - Lam A T U s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hZ' : ∀ᵐ s, s ∈ Ioo 0 T → Z s = jE ι (Fx s) - A s (U s) :=
      (ae_restrict_iff' measurableSet_Ioo).1 hS.hZ
    have hfin : ∀ᵐ s : ℝ, s ≠ 0 ∧ s ≠ T := by
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      have h1 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, h1] with s a1 a2 using ⟨a1, a2⟩
    filter_upwards [hZ', hfin] with s hs hs2 hsI
    have hsI' : s ∈ Icc 0 T := hsub (uIoc_subset_uIcc hsI)
    rw [Lam_of_mem hsI']
    exact hs ⟨lt_of_le_of_ne hsI'.1 (Ne.symm hs2.1), lt_of_le_of_ne hsI'.2 hs2.2⟩
  rw [hint, intervalIntegral.integral_sub ((jE ι).integrable_comp hS.hFi).intervalIntegrable
    hLi.intervalIntegrable, (jE ι).intervalIntegral_comp_comm hS.hFi.intervalIntegrable]
  simp only [stek, map_smul, smul_sub]

lemma setIntegral_uIoc_le {f : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hf0 : ∀ r, 0 ≤ f r) (hf : IntegrableOn f (Icc a b)) :
    ∫ r in Ι s t, f r ≤ ∫ r in a..b, f r := by
  have hab : a ≤ b := hs.1.trans hs.2
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_set (hf.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun r => hf0 r) ?_
  refine Eventually.of_forall fun r hr => ?_
  rcases le_total s t with hst | hst
  · rw [uIoc_of_le hst] at hr; exact ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩
  · rw [uIoc_of_ge hst] at hr; exact ⟨ht.1.trans_lt hr.1, hr.2.trans hs.2⟩

set_option maxHeartbeats 1000000 in
theorem cauchy_bound (hF : FormHyp T M A A') {θ lam : ℝ} (hθ : 0 < θ)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b h k ch ck : ℝ} (hab : a < b)
    (hsubab : Icc a b ⊆ Icc 0 T) (hh : h ≠ 0) (hk : k ≠ 0)
    (hadh : ∀ t ∈ Icc a b, uIcc t (t + h) ⊆ Icc 0 T)
    (hadk : ∀ t ∈ Icc a b, uIcc t (t + k) ⊆ Icc 0 T)
    (hch : ∀ t ∈ Icc a b, ∫ r in Ι t (t + h), ‖U r‖ ≤ ch)
    (hck : ∀ t ∈ Icc a b, ∫ r in Ι t (t + k), ‖U r‖ ≤ ck) :
    ∀ t ∈ Icc a b, ‖stek Vt h t - stek Vt k t‖ ^ 2 + θ / 2 * ‖stek U h t - stek U k t‖ ^ 2 ≤
      (b - a)⁻¹ * (∫ s in a..b, (‖stek Vt h s - stek Vt k s‖ ^ 2 +
          (|M| + 1) * ‖stek U h s - stek U k s‖ ^ 2)) + (|M| * (ch + ck)) ^ 2 +
      (∫ s in a..b, (2 * ‖stek Fx h s - stek Fx k s‖ * ‖stek Vt h s - stek Vt k s‖ +
          |M| * ‖stek U h s - stek U k s‖ ^ 2 +
          2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖) * ‖stek U h s - stek U k s‖)) +
      2 / θ * (|M| * (ch + ck)) ^ 2 + |lam| * ‖ι (stek U h t - stek U k t)‖ ^ 2 := by
  have hT : 0 ≤ T := (hsubab ⟨le_rfl, hab.le⟩).1.trans (hsubab ⟨le_rfl, hab.le⟩).2
  have hLi := Lam_integrable hF hT hS.hUi
  set L := Lam A T U with hL
  -- the difference tuple
  set P : ℝ → V := fun t => stek U h t - stek U k t with hP
  set p : ℝ → V := fun r => h⁻¹ • (U (r + h) - U r) - k⁻¹ • (U (r + k) - U r) with hp
  set π : ℝ → H := fun t => stek Vt h t - stek Vt k t with hπ
  set q : ℝ → H := fun r => h⁻¹ • (Vt (r + h) - Vt r) - k⁻¹ • (Vt (r + k) - Vt r) with hq
  set Y : ℝ → StrongDual ℝ V := fun t => stek L h t - stek L k t with hY
  set DY : ℝ → StrongDual ℝ V := fun r => h⁻¹ • (L (r + h) - L r) - k⁻¹ • (L (r + k) - L r)
    with hDY
  set G : ℝ → H := fun t => stek Fx h t - stek Fx k t with hG
  have iP : IsPrim P p a b := (stek_isPrim hS.hUi h a b).sub (stek_isPrim hS.hUi k a b)
  have iπ : IsPrim π q a b := (stek_isPrim hS.hVi h a b).sub (stek_isPrim hS.hVi k a b)
  have iY : IsPrim Y DY a b := (stek_isPrim hLi h a b).sub (stek_isPrim hLi k a b)
  have r1 : ∀ᵐ r ∂(volume.restrict (Icc a b)), ι (p r) = π r := by
    filter_upwards [tuple_rel1 hS hadh, tuple_rel1 hS hadk] with r e1 e2
    simp only [hp, hπ, map_sub, e1, e2]
  have r2 : ∀ᵐ r ∂(volume.restrict (Icc a b)), jE ι (q r) = jE ι (G r) - Y r := by
    filter_upwards [tuple_rel2 hF hS hadh, tuple_rel2 hF hS hadk] with r e1 e2
    simp only [hq, hG, hY, map_sub, e1, e2]
    abel
  obtain ⟨hgi, hEF⟩ := energy_formula ι A A' hF.hAM hF.hA'M hF.hsymm hF.hmeas hF.hftc hab.le hsubab
    iP iπ iY r1 r2
  -- bounds on the commutator
  set c := |M| * (ch + ck) with hc
  have hCb : ∀ s ∈ Icc a b, ∀ y, |A s (P s) y - Y s y| ≤ c * ‖y‖ := by
    intro s hs y
    have e1 := stek_C_bound hF hS.hUi hh (hadh s hs) y
    have e2 := stek_C_bound hF hS.hUi hk (hadk s hs) y
    rw [← hL] at e1 e2
    have hM0 := abs_nonneg M
    have eq : A s (P s) y - Y s y = (A s (stek U h s) - stek L h s) y -
        (A s (stek U k s) - stek L k s) y := by
      simp only [hP, hY, map_sub, sub_apply]; ring
    rw [eq]
    calc _ ≤ |(A s (stek U h s) - stek L h s) y| + |(A s (stek U k s) - stek L k s) y| :=
          abs_sub _ _
      _ ≤ |M| * ‖y‖ * (∫ r in Ι s (s + h), ‖U r‖) + |M| * ‖y‖ * (∫ r in Ι s (s + k), ‖U r‖) :=
          add_le_add e1 e2
      _ ≤ |M| * ‖y‖ * ch + |M| * ‖y‖ * ck := by
          gcongr
          · exact hch s hs
          · exact hck s hs
      _ = c * ‖y‖ := by rw [hc]; ring
  have hc0 : 0 ≤ c := by
    have := hCb a ⟨le_rfl, hab.le⟩ 0
    simp only [map_zero, sub_self, abs_zero, norm_zero, mul_zero] at this
    have h1 : 0 ≤ ch := (integral_nonneg fun _ => norm_nonneg _).trans (hch a ⟨le_rfl, hab.le⟩)
    have h2 : 0 ≤ ck := (integral_nonneg fun _ => norm_nonneg _).trans (hck a ⟨le_rfl, hab.le⟩)
    rw [hc]; positivity
  -- bound on the derivative term
  set gb : ℝ → ℝ := fun s => 2 * ‖G s‖ * ‖π s‖ + |M| * ‖P s‖ ^ 2 +
      2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖) * ‖P s‖ with hgb
  have hPc : ContinuousOn P (Icc a b) := iP.continuousOn
  have hπc : ContinuousOn π (Icc a b) := iπ.continuousOn
  have hGc : ContinuousOn G (Icc a b) :=
    ((stek_isPrim hS.hFi h a b).sub (stek_isPrim hS.hFi k a b)).continuousOn
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hgb_int : IntegrableOn gb (Icc a b) := by
    have c1 : ContinuousOn (fun s => 2 * ‖G s‖ * ‖π s‖ + |M| * ‖P s‖ ^ 2) (Icc a b) := by
      have := (continuous_norm.comp_continuousOn hGc)
      have := (continuous_norm.comp_continuousOn hπc)
      have := (continuous_norm.comp_continuousOn hPc)
      fun_prop
    have i1 : IntegrableOn _ (Icc a b) volume := c1.integrableOn_Icc
    have hUs : Integrable (fun s => ‖U (s + h)‖ + ‖U (s + k)‖) volume :=
      (hS.hUi.comp_add_right h).norm.add (hS.hUi.comp_add_right k).norm
    have i2 : IntegrableOn (fun s => 2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖) * ‖P s‖) (Icc a b) := by
      have : IntegrableOn (fun s => ‖P s‖ * (2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖))) (Icc a b) := by
        refine Integrable.bdd_mul (c := CP) ((hUs.const_mul (2 * |M|)).integrableOn) ?_ ?_
        · exact (continuous_norm.comp_continuousOn hPc).aestronglyMeasurable measurableSet_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_norm]; exact hCP s hs
      refine this.congr (Eventually.of_forall fun s => ?_); simp only; ring
    exact i1.add i2
  have hgb0 : ∀ s, 0 ≤ gb s := fun s => by simp only [hgb]; positivity
  have hg_le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∫ r in s..t, (2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
        2 * (DY r (P r) - A r (p r) (P r)))) ≤ ∫ r in a..b, gb r := by
    intro s hs t ht
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    refine le_trans ?_ (setIntegral_uIoc_le hs ht hgb0 hgb_int)
    refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc fun r hr => ?_
    · exact (hgi.mono_set (by
        rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hs ht)).def'.norm
    · exact hgb_int.mono_set (by
        intro x hx
        rcases le_total s t with hst | hst
        · rw [uIoc_of_le hst] at hx; exact ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩
        · rw [uIoc_of_ge hst] at hx; exact ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩)
    have hrab : r ∈ Icc a b := by
      rcases le_total s t with hst | hst
      · rw [uIoc_of_le hst] at hr; exact ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      · rw [uIoc_of_ge hst] at hr; exact ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩
    have hrT := hsubab hrab
    have hsubh := hadh r hrab
    have hsubk := hadk r hrab
    have eK : DY r (P r) - A r (p r) (P r) =
        (h⁻¹ • (L (r + h) - L r) - A r (h⁻¹ • (U (r + h) - U r))) (P r) -
        (k⁻¹ • (L (r + k) - L r) - A r (k⁻¹ • (U (r + k) - U r))) (P r) := by
      simp only [hDY, hp, map_sub, sub_apply]; ring
    have bK1 := stek_K_bound hF (U := U) hh hrT (hsubh right_mem_uIcc) (P r)
    have bK2 := stek_K_bound hF (U := U) hk hrT (hsubk right_mem_uIcc) (P r)
    have bA' := hF.hA'M r hrT (P r) (P r)
    have bin : |inner ℝ (G r) (π r)| ≤ ‖G r‖ * ‖π r‖ := abs_real_inner_le_norm _ _
    rw [Real.norm_eq_abs, eK]
    have hMa : M ≤ |M| := le_abs_self M
    have : |A' r (P r) (P r)| ≤ |M| * ‖P r‖ ^ 2 := by
      calc |A' r (P r) (P r)| ≤ M * ‖P r‖ * ‖P r‖ := bA'
        _ ≤ |M| * ‖P r‖ * ‖P r‖ := by gcongr
        _ = |M| * ‖P r‖ ^ 2 := by ring
    calc |2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
          2 * ((h⁻¹ • (L (r + h) - L r) - A r (h⁻¹ • (U (r + h) - U r))) (P r) -
          (k⁻¹ • (L (r + k) - L r) - A r (k⁻¹ • (U (r + k) - U r))) (P r))|
        ≤ 2 * |inner ℝ (G r) (π r)| + |A' r (P r) (P r)| +
          2 * (|(h⁻¹ • (L (r + h) - L r) - A r (h⁻¹ • (U (r + h) - U r))) (P r)| +
          |(k⁻¹ • (L (r + k) - L r) - A r (k⁻¹ • (U (r + k) - U r))) (P r)|) := by
          have := abs_sub ((h⁻¹ • (L (r + h) - L r) - A r (h⁻¹ • (U (r + h) - U r))) (P r))
            ((k⁻¹ • (L (r + k) - L r) - A r (k⁻¹ • (U (r + k) - U r))) (P r))
          have := abs_add_le (2 * inner ℝ (G r) (π r) - A' r (P r) (P r))
            (2 * ((h⁻¹ • (L (r + h) - L r) - A r (h⁻¹ • (U (r + h) - U r))) (P r) -
            (k⁻¹ • (L (r + k) - L r) - A r (k⁻¹ • (U (r + k) - U r))) (P r)))
          have := abs_sub (2 * inner ℝ (G r) (π r)) (A' r (P r) (P r))
          rw [abs_mul, abs_two] at *
          linarith
      _ ≤ gb r := by
          simp only [hgb]
          nlinarith [bK1, bK2, bin, this]
  -- now the main estimate
  intro t ht
  have htT := hsubab ht
  have hpt : ∀ s ∈ Icc a b, ‖π t‖ ^ 2 + A t (P t) (P t) - (∫ r in a..b, gb r) - 2 * c * ‖P t‖ ≤
      ‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2 + c ^ 2 := by
    intro s hs
    have hE := hEF s hs t ht
    have hsT := hsubab hs
    have b1 := hg_le s hs t ht
    have b2 : 2 * (A t (P t) (P t) - Y t (P t)) ≤ 2 * c * ‖P t‖ := by
      have := hCb t ht (P t); have := (abs_le.1 this).2; linarith
    have b3 : -A s (P s) (P s) + 2 * Y s (P s) ≤ (|M| + 1) * ‖P s‖ ^ 2 + c ^ 2 := by
      have e1 := hCb s hs (P s)
      have e2 := hF.hAM s hsT (P s) (P s)
      have hMa : M ≤ |M| := le_abs_self M
      have e3 : |A s (P s) (P s)| ≤ |M| * ‖P s‖ ^ 2 := by
        calc |A s (P s) (P s)| ≤ M * ‖P s‖ * ‖P s‖ := e2
          _ ≤ |M| * ‖P s‖ * ‖P s‖ := by gcongr
          _ = |M| * ‖P s‖ ^ 2 := by ring
      have e4 := (abs_le.1 e1).1
      have e5 := (abs_le.1 e3).2
      have e6 := (abs_le.1 e3).1
      nlinarith [sq_nonneg (‖P s‖ - c)]
    linarith
  have hint1 : IntervalIntegrable (fun s => ‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2 + c ^ 2) volume a b := by
    have : ContinuousOn (fun s => ‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2 + c ^ 2) (Icc a b) := by
      have := (continuous_norm.comp_continuousOn hπc)
      have := (continuous_norm.comp_continuousOn hPc)
      fun_prop
    exact (this.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have havg := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint1 hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (by
      have : ContinuousOn (fun s => ‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2) (Icc a b) := by
        have := (continuous_norm.comp_continuousOn hπc)
        have := (continuous_norm.comp_continuousOn hPc)
        fun_prop
      exact (this.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at havg
  have hba : 0 < b - a := by linarith
  have hX : ‖π t‖ ^ 2 + A t (P t) (P t) ≤ (b - a)⁻¹ * (∫ s in a..b, (‖π s‖ ^ 2 +
      (|M| + 1) * ‖P s‖ ^ 2)) + c ^ 2 + (∫ r in a..b, gb r) + 2 * c * ‖P t‖ := by
    have : (b - a) * (‖π t‖ ^ 2 + A t (P t) (P t) - (∫ r in a..b, gb r) - 2 * c * ‖P t‖) ≤
        (∫ s in a..b, (‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2)) + (b - a) * c ^ 2 := by linarith
    have h2 : ‖π t‖ ^ 2 + A t (P t) (P t) - (∫ r in a..b, gb r) - 2 * c * ‖P t‖ ≤
        (b - a)⁻¹ * (∫ s in a..b, (‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2)) + c ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hba.le)
      rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul, mul_add, ← mul_assoc (b - a)⁻¹,
        inv_mul_cancel₀ hba.ne', one_mul] at h3
      exact h3
    linarith
  have hco := hcoer t htT (P t)
  have hlam : lam * ‖ι (P t)‖ ^ 2 ≤ |lam| * ‖ι (P t)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hamgm : 2 * c * ‖P t‖ ≤ θ / 2 * ‖P t‖ ^ 2 + 2 / θ * c ^ 2 := by
    have : 0 ≤ (θ / 2) * (‖P t‖ - 2 / θ * c) ^ 2 := by positivity
    have e : (θ / 2) * (‖P t‖ - 2 / θ * c) ^ 2 = θ / 2 * ‖P t‖ ^ 2 - 2 * c * ‖P t‖ + 2 / θ * c ^ 2 := by
      field_simp; ring
    linarith
  show ‖π t‖ ^ 2 + θ / 2 * ‖P t‖ ^ 2 ≤ _
  simp only [hgb] at hX
  linarith

end win

end HypW

-- ===== ECConv =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section conv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma stek_rep {F : ℝ → E} (hFi : Integrable F volume) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    stek F h t = ∫ θ in Ioc (0:ℝ) 1, F (t + θ * h) := by
  have e := stek_sub hFi hh t
  have hi : IntervalIntegrable (fun θ => F (t + θ * h)) volume 0 1 := by
    have hi0 : Integrable (fun θ => F (h * θ + t)) volume :=
      (hFi.comp_add_right t).comp_mul_left' hh
    have e' : (fun θ => F (t + θ * h)) = fun θ => F (h * θ + t) := by
      funext θ; congr 1; ring
    rw [e']; exact hi0.intervalIntegrable
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul, intervalIntegral.integral_of_le zero_le_one] at e
  rw [sub_eq_iff_eq_add] at e
  rw [e]; abel

lemma stek_cont {F : ℝ → E} (hFi : Integrable F volume) (h : ℝ) : Continuous (stek F h) := by
  have hc : Continuous (fun t => ∫ r in (0:ℝ)..t, F r) :=
    intervalIntegral.continuous_primitive (fun _ _ => hFi.intervalIntegrable) 0
  have e : stek F h = fun t => h⁻¹ • ((∫ r in (0:ℝ)..t + h, F r) - ∫ r in (0:ℝ)..t, F r) := by
    funext t
    simp only [stek]
    rw [intervalIntegral.integral_interval_sub_left hFi.intervalIntegrable hFi.intervalIntegrable]
  rw [e]
  exact continuous_const.smul ((hc.comp (continuous_id.add continuous_const)).sub hc)

lemma stek_memLp {F : ℝ → E} (hF2 : MemLp F 2 volume) (hFm : StronglyMeasurable F)
    (hFi : Integrable F volume) {h : ℝ} (hh : h ≠ 0) :
    MemLp (stek F h) 2 volume ∧ eLpNorm (stek F h) 2 volume ≤ eLpNorm F 2 volume := by
  have hle : eLpNorm (stek F h) 2 volume ≤ eLpNorm F 2 volume := by
    have e : stek F h = fun t => ∫ θ in Ioc (0:ℝ) 1, F (t + θ * h) := funext (stek_rep hFi hh)
    rw [e]
    refine avg_eLpNorm_le (g := fun θ t => F (t + θ * h)) ?_ ?_
    · exact hFm.comp_measurable (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 + p.1 * h)
    · intro θ _
      exact (eLpNorm_shift hFm.aestronglyMeasurable (θ * h) 2).le
  exact ⟨⟨(stek_cont hFi h).aestronglyMeasurable, hle.trans_lt hF2.2⟩, hle⟩

end conv

lemma int_sq_eq {X : Type*} [NormedAddCommGroup X] {μ : Measure ℝ} {g : ℝ → X}
    (hg : MemLp g 2 μ) : ∫ t, ‖g t‖ ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  have e := hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hI0 : 0 ≤ ∫ a, ‖g a‖ ^ (2:ℝ≥0∞).toReal ∂μ := integral_nonneg fun a => by positivity
  rw [e, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hI0]
  simp only [ENNReal.toReal_ofNat]
  norm_num

lemma interval_sq_le_whole {X : Type*} [NormedAddCommGroup X] {g : ℝ → X}
    (hg : MemLp g 2 volume) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖g t‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hg.norm.integrable_sq (Eventually.of_forall fun t => sq_nonneg _)

/-- Cauchy–Schwarz for interval integrals. -/
lemma cs_interval {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    ∫ t in a..b, f t * g t ≤
      Real.sqrt (∫ t in a..b, f t ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, g t ^ 2
  set C := ∫ t in a..b, f t * g t
  have hquad : ∀ l : ℝ, 0 ≤ l ^ 2 * A - 2 * l * C + B := by
    intro l
    have h0 : 0 ≤ ∫ t in a..b, (l * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have e : ∫ t in a..b, (l * f t - g t) ^ 2 = l ^ 2 * A - 2 * l * C + B := by
      have : ∀ t, (l * f t - g t) ^ 2 = l ^ 2 * f t ^ 2 - 2 * l * (f t * g t) + g t ^ 2 := by
        intro t; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
        intervalIntegral.integral_sub (hf2.const_mul _) (hfg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hC2 : C ^ 2 ≤ A * B := by
    rcases hA.eq_or_lt with h | h
    · have hC : C = 0 := by
        by_contra hC
        have := hquad ((B + 1) / (2 * C))
        rw [← h] at this
        have e : ((B + 1) / (2 * C)) ^ 2 * 0 - 2 * ((B + 1) / (2 * C)) * C + B = -1 := by
          field_simp; ring
        linarith
      rw [hC, ← h]; simp
    · have := hquad (C / A)
      field_simp at this
      nlinarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

section V
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma int_uIoc_le_sqrt {U : ℝ → V} (hU2 : MemLp U 2 volume) (hUi : Integrable U volume)
    (t h : ℝ) : ∫ r in Ι t (t + h), ‖U r‖ ≤ Real.sqrt |h| * Real.sqrt (∫ r, ‖U r‖ ^ 2) := by
  have hmm : min t (t + h) ≤ max t (t + h) := min_le_max
  have e : ∫ r in Ι t (t + h), ‖U r‖ = ∫ r in (min t (t + h))..(max t (t + h)), ‖U r‖ := by
    rw [intervalIntegral.integral_of_le hmm]; rfl
  have hlen : max t (t + h) - min t (t + h) = |h| := by
    rw [max_sub_min_eq_abs, add_sub_cancel_left]
  have h1 := sq_intervalIntegral_le' hmm (g := fun r => ‖U r‖) hUi.norm.intervalIntegrable
    hU2.norm.integrable_sq.intervalIntegrable
  rw [hlen] at h1
  have h2 := interval_sq_le_whole hU2 hmm
  have hnn : 0 ≤ ∫ r in (min t (t + h))..(max t (t + h)), ‖U r‖ :=
    intervalIntegral.integral_nonneg hmm fun _ _ => norm_nonneg _
  rw [e, ← Real.sqrt_mul (abs_nonneg h), ← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt (h1.trans ?_)
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg h)

end V

end HypW

-- ===== ECLim =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section lim
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : V →L[ℝ] H} {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {U : ℝ → V} {Vt : ℝ → H}
  {Z : ℝ → StrongDual ℝ V} {Fx : ℝ → H} {Ub : ℝ → H} {Wb : ℝ → StrongDual ℝ V}

lemma ae_ioc_of_ioo {T a b : ℝ} {p : ℝ → Prop} (hp : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), p r)
    (hsub : Ι a b ⊆ Icc 0 T) : ∀ᵐ r, r ∈ Ι a b → p r := by
  have h1 : ∀ᵐ r, r ∈ Ioo 0 T → p r := (ae_restrict_iff' measurableSet_Ioo).1 hp
  have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT : ∀ᵐ r : ℝ, r ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, h0, hT] with r hr a0 aT hrI
  have := hsub hrI
  exact hr ⟨lt_of_le_of_ne this.1 (Ne.symm a0), lt_of_le_of_ne this.2 aT⟩

lemma iota_stek (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {h t : ℝ}
    (hsub : uIcc t (t + h) ⊆ Icc 0 T) : ι (stek U h t) = stek Ub h t := by
  simp only [stek, map_smul]
  congr 1
  rw [← ι.intervalIntegral_comp_comm hS.hUi.intervalIntegrable]
  refine intervalIntegral.integral_congr_ae ?_
  exact ae_ioc_of_ioo hS.hUbae (uIoc_subset_uIcc.trans hsub)

lemma tendsto_E (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → X} (hF2 : MemLp F 2 volume) (hFm : StronglyMeasurable F) (hFi : Integrable F volume)
    {hs : ℕ → ℝ} (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖stek F (hs n) t - F t‖ ^ 2) atTop (𝓝 0) := by
  have h1 := stek_tendsto hF2 hFm hFi
  have h2 : Tendsto hs atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hs0⟩
  have h3 := h1.comp h2
  have e : ∀ n, ∫ t, ‖stek F (hs n) t - F t‖ ^ 2 =
      (eLpNorm (fun t => stek F (hs n) t - F t) 2 volume).toReal ^ 2 := fun n =>
    int_sq_eq ((stek_memLp hF2 hFm hFi (hs0 n)).1.sub hF2)
  simp_rw [e]
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  simpa using h4.pow 2

lemma sq_diff_int_le {X : Type*} [NormedAddCommGroup X] {f g u : ℝ → X}
    (hf : MemLp (fun t => f t - u t) 2 volume) (hg : MemLp (fun t => g t - u t) 2 volume)
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn (fun t => f t - g t) (Icc a b)) :
    ∫ t in a..b, ‖f t - g t‖ ^ 2 ≤
      2 * (∫ t, ‖f t - u t‖ ^ 2) + 2 * ∫ t, ‖g t - u t‖ ^ 2 := by
  have i1 := hf.norm.integrable_sq
  have i2 := hg.norm.integrable_sq
  calc ∫ t in a..b, ‖f t - g t‖ ^ 2 ≤ ∫ t in a..b, (2 * ‖f t - u t‖ ^ 2 + 2 * ‖g t - u t‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hab
          ((((continuous_norm.comp_continuousOn hc).pow 2).mono
            (by rw [uIcc_of_le hab])).intervalIntegrable)
          (((i1.const_mul 2).add (i2.const_mul 2)).intervalIntegrable) fun t _ => ?_
        have : f t - g t = (f t - u t) - (g t - u t) := by abel
        rw [this]
        have := norm_sub_le (f t - u t) (g t - u t)
        nlinarith [norm_nonneg (f t - u t), norm_nonneg (g t - u t), norm_nonneg ((f t - u t) - (g t - u t)),
          sq_nonneg (‖f t - u t‖ - ‖g t - u t‖)]
    _ ≤ ∫ t, (2 * ‖f t - u t‖ ^ 2 + 2 * ‖g t - u t‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral ((i1.const_mul 2).add (i2.const_mul 2))
          (Eventually.of_forall fun t => by positivity)
    _ = 2 * (∫ t, ‖f t - u t‖ ^ 2) + 2 * ∫ t, ‖g t - u t‖ ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]

lemma stek_diff_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → X} (hF2 : MemLp F 2 volume) (hFm : StronglyMeasurable F) (hFi : Integrable F volume)
    {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖stek F h t - stek F k t‖ ^ 2 ≤ 4 * ∫ t, ‖F t‖ ^ 2 := by
  obtain ⟨m1, l1⟩ := stek_memLp hF2 hFm hFi hh
  obtain ⟨m2, l2⟩ := stek_memLp hF2 hFm hFi hk
  have hm : MemLp (fun t => stek F h t - stek F k t) 2 volume := m1.sub m2
  refine (interval_sq_le_whole hm hab).trans ?_
  rw [int_sq_eq hm, int_sq_eq hF2]
  have hle : eLpNorm (fun t => stek F h t - stek F k t) 2 volume ≤ 2 * eLpNorm F 2 volume := by
    refine (eLpNorm_sub_le m1.1 m2.1 (by norm_num)).trans ?_
    rw [two_mul]; exact add_le_add l1 l2
  have hfin : eLpNorm F 2 volume ≠ ⊤ := hF2.2.ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hle
  rw [ENNReal.toReal_mul] at this
  simp only [ENNReal.toReal_ofNat] at this
  have h0 : 0 ≤ (eLpNorm (fun t => stek F h t - stek F k t) 2 volume).toReal := ENNReal.toReal_nonneg
  nlinarith

lemma shift_sq_le {U : ℝ → V} (hU2 : MemLp U 2 volume) (h : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖U (t + h)‖ ^ 2 ≤ ∫ t, ‖U t‖ ^ 2 := by
  have hm : MemLp (fun t => U (t + h)) 2 volume := memLp_shift hU2 h
  refine (interval_sq_le_whole hm hab).trans (le_of_eq ?_)
  exact integral_add_right_eq_self (fun t => ‖U t‖ ^ 2) h

lemma arith_final {a b M NU NF θ lam η sh sk Iπ IP IGπ IUhP IUkP ιP : ℝ} (hba : 0 < b - a)
    (hθ : 0 < θ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hNU0 : 0 ≤ NU) (hNF0 : 0 ≤ NF)
    (hsh0 : 0 ≤ sh) (hsh : sh ≤ η) (hsk0 : 0 ≤ sk) (hsk : sk ≤ η)
    (hIπ : Iπ ≤ 4 * η) (hIP : IP ≤ 4 * η) (hIP0 : 0 ≤ IP)
    (hIGπ : IGπ ≤ 2 * NF * (2 * Real.sqrt η)) (hIUhP : IUhP ≤ NU * (2 * Real.sqrt η))
    (hIUkP : IUkP ≤ NU * (2 * Real.sqrt η)) (hιP0 : 0 ≤ ιP) (hιP : ιP ≤ 2 * η) :
    (b - a)⁻¹ * (Iπ + (|M| + 1) * IP) + (|M| * (sh * NU + sk * NU)) ^ 2 +
      (2 * IGπ + |M| * IP + 2 * |M| * (IUhP + IUkP)) +
      2 / θ * (|M| * (sh * NU + sk * NU)) ^ 2 + |lam| * ιP ^ 2 ≤
    ((b - a)⁻¹ * (4 + 4 * (|M| + 1)) + 4 * M ^ 2 * NU ^ 2 + 8 * NF + 4 * |M| +
      8 * |M| * NU + 8 / θ * M ^ 2 * NU ^ 2 + 4 * |lam|) * Real.sqrt η := by
  have hsq0 := Real.sqrt_nonneg η
  have hηsq : η ≤ Real.sqrt η := by rw [Real.le_sqrt hη0.le hη0.le]; nlinarith
  have hM0 := abs_nonneg M
  have hl0 := abs_nonneg lam
  have hbi : 0 ≤ (b - a)⁻¹ := inv_nonneg.2 hba.le
  have t1 : (b - a)⁻¹ * (Iπ + (|M| + 1) * IP) ≤ (b - a)⁻¹ * (4 + 4 * (|M| + 1)) * η := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hbi
    have := mul_le_mul_of_nonneg_left hIP (by positivity : (0:ℝ) ≤ |M| + 1)
    linarith
  have hc : |M| * (sh * NU + sk * NU) ≤ |M| * (2 * η * NU) := by
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have := mul_le_mul_of_nonneg_right hsh hNU0
    have := mul_le_mul_of_nonneg_right hsk hNU0
    linarith
  have hc0 : 0 ≤ |M| * (sh * NU + sk * NU) := by positivity
  have hc2 : (|M| * (sh * NU + sk * NU)) ^ 2 ≤ 4 * M ^ 2 * NU ^ 2 * η := by
    have h1 := pow_le_pow_left₀ hc0 hc 2
    have hM2 : |M| ^ 2 = M ^ 2 := sq_abs M
    have h2 : (|M| * (2 * η * NU)) ^ 2 = 4 * M ^ 2 * NU ^ 2 * η ^ 2 := by rw [mul_pow, hM2]; ring
    have h3 : η ^ 2 ≤ η := by nlinarith
    have h4 : 0 ≤ 4 * M ^ 2 * NU ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h3 h4
    linarith
  have t3 : 2 * IGπ + |M| * IP + 2 * |M| * (IUhP + IUkP) ≤
      8 * NF * Real.sqrt η + 4 * |M| * η + 8 * |M| * NU * Real.sqrt η := by
    have := mul_le_mul_of_nonneg_left hIP hM0
    have := mul_le_mul_of_nonneg_left (add_le_add hIUhP hIUkP) (by positivity : (0:ℝ) ≤ 2 * |M|)
    nlinarith
  have t4 : 2 / θ * (|M| * (sh * NU + sk * NU)) ^ 2 ≤ 2 / θ * (4 * M ^ 2 * NU ^ 2) * η := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc2 (by positivity)
  have t5 : |lam| * ιP ^ 2 ≤ 4 * |lam| * η := by
    have h1 := pow_le_pow_left₀ hιP0 hιP 2
    have h2 : (2 * η) ^ 2 ≤ 4 * η := by nlinarith
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hl0
    linarith
  have hsum : (b - a)⁻¹ * (4 + 4 * (|M| + 1)) * η + 4 * M ^ 2 * NU ^ 2 * η +
      (8 * NF * Real.sqrt η + 4 * |M| * η + 8 * |M| * NU * Real.sqrt η) +
      2 / θ * (4 * M ^ 2 * NU ^ 2) * η + 4 * |lam| * η ≤
      ((b - a)⁻¹ * (4 + 4 * (|M| + 1)) + 4 * M ^ 2 * NU ^ 2 + 8 * NF + 4 * |M| +
      8 * |M| * NU + 8 / θ * M ^ 2 * NU ^ 2 + 4 * |lam|) * Real.sqrt η := by
    have e : ((b - a)⁻¹ * (4 + 4 * (|M| + 1)) + 4 * M ^ 2 * NU ^ 2 + 8 * NF + 4 * |M| +
      8 * |M| * NU + 8 / θ * M ^ 2 * NU ^ 2 + 4 * |lam|) * Real.sqrt η =
      (b - a)⁻¹ * (4 + 4 * (|M| + 1)) * Real.sqrt η + 4 * M ^ 2 * NU ^ 2 * Real.sqrt η +
      (8 * NF * Real.sqrt η + 4 * |M| * Real.sqrt η + 8 * |M| * NU * Real.sqrt η) +
      2 / θ * (4 * M ^ 2 * NU ^ 2) * Real.sqrt η + 4 * |lam| * Real.sqrt η := by ring
    rw [e]
    gcongr
  linarith

lemma cs_shift_P {U : ℝ → V} (hU2 : MemLp U 2 volume) {P : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hPc : ContinuousOn P (Icc a b)) (h' : ℝ) :
    IntervalIntegrable (fun s => ‖U (s + h')‖ * ‖P s‖) volume a b ∧
    ∫ s in a..b, ‖U (s + h')‖ * ‖P s‖ ≤
      Real.sqrt (∫ t, ‖U t‖ ^ 2) * Real.sqrt (∫ s in a..b, ‖P s‖ ^ 2) := by
  have hm : MemLp (fun s => U (s + h')) 2 volume := memLp_shift hU2 h'
  have i1 : IntervalIntegrable (fun s => ‖U (s + h')‖ ^ 2) volume a b :=
    hm.norm.integrable_sq.intervalIntegrable
  have nP := continuous_norm.comp_continuousOn hPc
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have i3 : IntervalIntegrable (fun s => ‖U (s + h')‖ * ‖P s‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have : IntegrableOn (fun s => ‖P s‖ * ‖U (s + h')‖) (Icc a b) := by
      refine Integrable.bdd_mul (c := CP) ((hm.restrict (Icc a b)).integrable (by norm_num)).norm ?_ ?_
      · exact nP.aestronglyMeasurable measurableSet_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_norm]; exact hCP s hs
    exact this.congr (Eventually.of_forall fun s => mul_comm _ _)
  have i2 : IntervalIntegrable (fun s => ‖P s‖ ^ 2) volume a b :=
    ((nP.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  refine ⟨i3, (cs_interval hab i1 i2 i3).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (shift_sq_le hU2 h' hab)

lemma int_gb_split {G π : ℝ → H} {P : ℝ → V} {U : ℝ → V} {M a b h k : ℝ}
    (iGπ : IntervalIntegrable (fun s => ‖G s‖ * ‖π s‖) volume a b)
    (iP2 : IntervalIntegrable (fun s => ‖P s‖ ^ 2) volume a b)
    (iUh : IntervalIntegrable (fun s => ‖U (s + h)‖ * ‖P s‖) volume a b)
    (iUk : IntervalIntegrable (fun s => ‖U (s + k)‖ * ‖P s‖) volume a b) :
    ∫ s in a..b, (2 * ‖G s‖ * ‖π s‖ + |M| * ‖P s‖ ^ 2 +
      2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖) * ‖P s‖) =
    2 * (∫ s in a..b, ‖G s‖ * ‖π s‖) + |M| * (∫ s in a..b, ‖P s‖ ^ 2) +
      2 * |M| * ((∫ s in a..b, ‖U (s + h)‖ * ‖P s‖) + ∫ s in a..b, ‖U (s + k)‖ * ‖P s‖) := by
  have e : ∀ s, 2 * ‖G s‖ * ‖π s‖ + |M| * ‖P s‖ ^ 2 +
      2 * |M| * (‖U (s + h)‖ + ‖U (s + k)‖) * ‖P s‖ =
      2 * (‖G s‖ * ‖π s‖) + |M| * ‖P s‖ ^ 2 +
      2 * |M| * (‖U (s + h)‖ * ‖P s‖ + ‖U (s + k)‖ * ‖P s‖) := fun s => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((iGπ.const_mul 2).add (iP2.const_mul _))
      ((iUh.add iUk).const_mul _),
    intervalIntegral.integral_add (iGπ.const_mul 2) (iP2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add iUh iUk]

lemma int_T1_split {π : ℝ → H} {P : ℝ → V} {M a b : ℝ}
    (iπ2 : IntervalIntegrable (fun s => ‖π s‖ ^ 2) volume a b)
    (iP2 : IntervalIntegrable (fun s => ‖P s‖ ^ 2) volume a b) :
    ∫ s in a..b, (‖π s‖ ^ 2 + (|M| + 1) * ‖P s‖ ^ 2) =
      (∫ s in a..b, ‖π s‖ ^ 2) + (|M| + 1) * ∫ s in a..b, ‖P s‖ ^ 2 := by
  rw [intervalIntegral.integral_add iπ2 (iP2.const_mul _), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1000000 in
/-- The pointwise Cauchy estimate for two admissible parameters, in terms of `η`. -/
theorem pair_bound (hF : FormHyp T M A A') {θ lam : ℝ} (hθ : 0 < θ)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b : ℝ} (hab : a < b) (hsubab : Icc a b ⊆ Icc 0 T)
    {h k η : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hadh : ∀ t ∈ Icc a b, uIcc t (t + h) ⊆ Icc 0 T)
    (hadk : ∀ t ∈ Icc a b, uIcc t (t + k) ⊆ Icc 0 T)
    (e1h : ∫ t, ‖stek U h t - U t‖ ^ 2 ≤ η) (e1k : ∫ t, ‖stek U k t - U t‖ ^ 2 ≤ η)
    (e2h : ∫ t, ‖stek Vt h t - Vt t‖ ^ 2 ≤ η) (e2k : ∫ t, ‖stek Vt k t - Vt t‖ ^ 2 ≤ η)
    (sh : Real.sqrt |h| ≤ η) (sk : Real.sqrt |k| ≤ η)
    (uh : ∀ t ∈ Icc a b, ‖stek Ub h t - Ub t‖ ≤ η)
    (uk : ∀ t ∈ Icc a b, ‖stek Ub k t - Ub t‖ ≤ η) :
    ∀ t ∈ Icc a b, ‖stek Vt h t - stek Vt k t‖ ^ 2 +
        θ / 2 * ‖stek U h t - stek U k t‖ ^ 2 ≤
      ((b - a)⁻¹ * (4 + 4 * (|M| + 1)) + 4 * M ^ 2 * (Real.sqrt (∫ t, ‖U t‖ ^ 2)) ^ 2 +
        8 * Real.sqrt (∫ t, ‖Fx t‖ ^ 2) + 4 * |M| + 8 * |M| * Real.sqrt (∫ t, ‖U t‖ ^ 2) +
        8 / θ * M ^ 2 * (Real.sqrt (∫ t, ‖U t‖ ^ 2)) ^ 2 + 4 * |lam|) * Real.sqrt η := by
  intro t ht
  have hNU0 := Real.sqrt_nonneg (∫ t, ‖U t‖ ^ 2)
  have hNF0 := Real.sqrt_nonneg (∫ t, ‖Fx t‖ ^ 2)
  have key := cauchy_bound hF hθ hcoer hS hab hsubab hh hk hadh hadk
    (ch := Real.sqrt |h| * Real.sqrt (∫ t, ‖U t‖ ^ 2))
    (ck := Real.sqrt |k| * Real.sqrt (∫ t, ‖U t‖ ^ 2))
    (fun t _ => int_uIoc_le_sqrt hS.hU2 hS.hUi t h)
    (fun t _ => int_uIoc_le_sqrt hS.hU2 hS.hUi t k) t ht
  have hPc : ContinuousOn (fun s => stek U h s - stek U k s) (Icc a b) :=
    ((stek_cont hS.hUi h).sub (stek_cont hS.hUi k)).continuousOn
  have hπc : ContinuousOn (fun s => stek Vt h s - stek Vt k s) (Icc a b) :=
    ((stek_cont hS.hVi h).sub (stek_cont hS.hVi k)).continuousOn
  have hGc : ContinuousOn (fun s => stek Fx h s - stek Fx k s) (Icc a b) :=
    ((stek_cont hS.hFi h).sub (stek_cont hS.hFi k)).continuousOn
  have huab : uIcc a b = Icc a b := uIcc_of_le hab.le
  have nP := continuous_norm.comp_continuousOn hPc
  have nπ := continuous_norm.comp_continuousOn hπc
  have nG := continuous_norm.comp_continuousOn hGc
  have iP2 : IntervalIntegrable (fun s => ‖stek U h s - stek U k s‖ ^ 2) volume a b :=
    ((nP.pow 2).mono (by rw [huab])).intervalIntegrable
  have iπ2 : IntervalIntegrable (fun s => ‖stek Vt h s - stek Vt k s‖ ^ 2) volume a b :=
    ((nπ.pow 2).mono (by rw [huab])).intervalIntegrable
  have iG2 : IntervalIntegrable (fun s => ‖stek Fx h s - stek Fx k s‖ ^ 2) volume a b :=
    ((nG.pow 2).mono (by rw [huab])).intervalIntegrable
  have iGπ : IntervalIntegrable (fun s => ‖stek Fx h s - stek Fx k s‖ *
      ‖stek Vt h s - stek Vt k s‖) volume a b :=
    ((nG.mul nπ).mono (by rw [huab])).intervalIntegrable
  obtain ⟨iUh, cUh⟩ := cs_shift_P hS.hU2 hab.le hPc h
  obtain ⟨iUk, cUk⟩ := cs_shift_P hS.hU2 hab.le hPc k
  rw [int_gb_split iGπ iP2 iUh iUk, int_T1_split iπ2 iP2] at key
  -- L² bounds
  have bP : ∫ s in a..b, ‖stek U h s - stek U k s‖ ^ 2 ≤ 4 * η := by
    have := sq_diff_int_le (f := stek U h) (g := stek U k) (u := U)
      ((stek_memLp hS.hU2 hS.hUm hS.hUi hh).1.sub hS.hU2)
      ((stek_memLp hS.hU2 hS.hUm hS.hUi hk).1.sub hS.hU2) hab.le hPc
    linarith
  have bπ : ∫ s in a..b, ‖stek Vt h s - stek Vt k s‖ ^ 2 ≤ 4 * η := by
    have := sq_diff_int_le (f := stek Vt h) (g := stek Vt k) (u := Vt)
      ((stek_memLp hS.hV2 hS.hVm hS.hVi hh).1.sub hS.hV2)
      ((stek_memLp hS.hV2 hS.hVm hS.hVi hk).1.sub hS.hV2) hab.le hπc
    linarith
  have bG := stek_diff_sq_le hS.hF2 hS.hFm hS.hFi hh hk hab.le (a := a) (b := b)
  have hFsq : ∫ t, ‖Fx t‖ ^ 2 = (Real.sqrt (∫ t, ‖Fx t‖ ^ 2)) ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have sP : Real.sqrt (∫ s in a..b, ‖stek U h s - stek U k s‖ ^ 2) ≤ 2 * Real.sqrt η := by
    calc _ ≤ Real.sqrt (4 * η) := Real.sqrt_le_sqrt bP
      _ = 2 * Real.sqrt η := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have sπ : Real.sqrt (∫ s in a..b, ‖stek Vt h s - stek Vt k s‖ ^ 2) ≤ 2 * Real.sqrt η := by
    calc _ ≤ Real.sqrt (4 * η) := Real.sqrt_le_sqrt bπ
      _ = 2 * Real.sqrt η := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have sG : Real.sqrt (∫ s in a..b, ‖stek Fx h s - stek Fx k s‖ ^ 2) ≤
      2 * Real.sqrt (∫ t, ‖Fx t‖ ^ 2) := by
    calc _ ≤ Real.sqrt (4 * (Real.sqrt (∫ t, ‖Fx t‖ ^ 2)) ^ 2) := by
          rw [← hFsq]; exact Real.sqrt_le_sqrt bG
      _ = 2 * Real.sqrt (∫ t, ‖Fx t‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hNF0]; norm_num
  have cGπ : ∫ s in a..b, ‖stek Fx h s - stek Fx k s‖ * ‖stek Vt h s - stek Vt k s‖ ≤
      2 * Real.sqrt (∫ t, ‖Fx t‖ ^ 2) * (2 * Real.sqrt η) :=
    (cs_interval hab.le iG2 iπ2 iGπ).trans (mul_le_mul sG sπ (Real.sqrt_nonneg _) (by positivity))
  have cUh' := cUh.trans (mul_le_mul_of_nonneg_left sP hNU0)
  have cUk' := cUk.trans (mul_le_mul_of_nonneg_left sP hNU0)
  have hιP : ‖ι (stek U h t - stek U k t)‖ ≤ 2 * η := by
    have e : ι (stek U h t - stek U k t) = (stek Ub h t - Ub t) - (stek Ub k t - Ub t) := by
      rw [sub_sub_sub_cancel_right, map_sub, iota_stek hS (hadh t ht), iota_stek hS (hadk t ht)]
    rw [e]
    have := uh t ht
    have := uk t ht
    refine (norm_sub_le _ _).trans ?_
    linarith
  refine key.trans ?_
  exact arith_final (by linarith) hθ hη0 hη1 hNU0 hNF0 (Real.sqrt_nonneg _) sh
    (Real.sqrt_nonneg _) sk bπ bP (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _)
    cGπ cUh' cUk' (norm_nonneg _) hιP

set_option maxHeartbeats 1000000 in
theorem window_cauchy (hF : FormHyp T M A A') {θ lam : ℝ} (hθ : 0 < θ)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b : ℝ} (hab : a < b) (hsubab : Icc a b ⊆ Icc 0 T)
    (hs : ℕ → ℝ) (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0))
    (hadm : ∀ n, ∀ t ∈ Icc a b, uIcc t (t + hs n) ⊆ Icc 0 T) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc a b,
      ‖stek Vt (hs m) t - stek Vt (hs n) t‖ ^ 2 +
        θ / 2 * ‖stek U (hs m) t - stek U (hs n) t‖ ^ 2 ≤ ε := by
  intro ε hε
  set K := (b - a)⁻¹ * (4 + 4 * (|M| + 1)) + 4 * M ^ 2 * (Real.sqrt (∫ t, ‖U t‖ ^ 2)) ^ 2 +
        8 * Real.sqrt (∫ t, ‖Fx t‖ ^ 2) + 4 * |M| + 8 * |M| * Real.sqrt (∫ t, ‖U t‖ ^ 2) +
        8 / θ * M ^ 2 * (Real.sqrt (∫ t, ‖U t‖ ^ 2)) ^ 2 + 4 * |lam| with hK
  have hba : 0 < b - a := by linarith
  have hK0 : 0 ≤ K := by
    have := Real.sqrt_nonneg (∫ t, ‖U t‖ ^ 2); have := Real.sqrt_nonneg (∫ t, ‖Fx t‖ ^ 2)
    positivity
  set η := min 1 ((ε / (K + 1)) ^ 2) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hsqη : Real.sqrt η ≤ ε / (K + 1) := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  have hUbc : ContinuousOn Ub (Icc 0 T) := (show IsPrim Ub Vt 0 T from
    ⟨hS.hVi.integrableOn, hS.hUb⟩).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := stek_unif hUbc hη0
  have hE1 := tendsto_E V hS.hU2 hS.hUm hS.hUi hs0 hlim
  have hE2 := tendsto_E H hS.hV2 hS.hVm hS.hVi hs0 hlim
  have ev1 : ∀ᶠ n in atTop, ∫ t, ‖stek U (hs n) t - U t‖ ^ 2 ≤ η :=
    hE1.eventually (ge_mem_nhds hη0)
  have ev2 : ∀ᶠ n in atTop, ∫ t, ‖stek Vt (hs n) t - Vt t‖ ^ 2 ≤ η :=
    hE2.eventually (ge_mem_nhds hη0)
  have ev3 : ∀ᶠ n in atTop, |hs n| < min δ (η ^ 2) := by
    have := hlim.eventually (Metric.ball_mem_nhds 0 (lt_min hδ (by positivity : (0:ℝ) < η ^ 2)))
    filter_upwards [this] with n hn
    rw [Real.dist_0_eq_abs] at hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  obtain ⟨e1m, e2m, e3m⟩ := hN m hm
  obtain ⟨e1n, e2n, e3n⟩ := hN n hn
  have hsm : Real.sqrt |hs m| ≤ η := by
    rw [Real.sqrt_le_left hη0.le]; exact e3m.le.trans (min_le_right _ _)
  have hsn : Real.sqrt |hs n| ≤ η := by
    rw [Real.sqrt_le_left hη0.le]; exact e3n.le.trans (min_le_right _ _)
  have hb := pair_bound hF hθ hcoer hS hab hsubab (hs0 m) (hs0 n) hη0 hη1 (hadm m) (hadm n)
    e1m e1n e2m e2n hsm hsn
    (fun t ht => hδ' (hs m) (hs0 m) (e3m.trans_le (min_le_left _ _)) t (hadm m t ht))
    (fun t ht => hδ' (hs n) (hs0 n) (e3n.trans_le (min_le_left _ _)) t (hadm n t ht)) t ht
  refine hb.trans ?_
  rw [← hK]
  calc K * Real.sqrt η ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hsqη hK0
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

end lim

end HypW

-- ===== ECLim2 =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section lim2
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : V →L[ℝ] H} {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {U : ℝ → V} {Vt : ℝ → H}
  {Z : ℝ → StrongDual ℝ V} {Fx : ℝ → H} {Ub : ℝ → H} {Wb : ℝ → StrongDual ℝ V}

/-- Uniform limit plus `L²` limit give an a.e. identification. -/
lemma limit_ae_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → X} (hF2 : MemLp F 2 volume) (hFm : StronglyMeasurable F) (hFi : Integrable F volume)
    {hs : ℕ → ℝ} (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0)) {S : Set ℝ} {f : ℝ → X}
    (hpt : ∀ t ∈ S, Tendsto (fun n => stek F (hs n) t) atTop (𝓝 (f t))) :
    ∀ᵐ t, t ∈ S → f t = F t := by
  have h1 := stek_tendsto hF2 hFm hFi
  have h2 : Tendsto hs atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hs0⟩
  have h3 := h1.comp h2
  have hm : TendstoInMeasure volume (fun n => stek F (hs n)) atTop F := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (stek_cont hFi (hs n)).aestronglyMeasurable) hFm.aestronglyMeasurable ?_
    exact h3
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae] with t ht htS
  exact tendsto_nhds_unique ((hpt t htS).comp hns.tendsto_atTop) ht

set_option maxHeartbeats 1000000 in
theorem window_limit (hF : FormHyp T M A A') {θ lam : ℝ} (hθ : 0 < θ)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b : ℝ} (hab : a < b) (hsubab : Icc a b ⊆ Icc 0 T)
    (hs : ℕ → ℝ) (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0))
    (hadm : ∀ n, ∀ t ∈ Icc a b, uIcc t (t + hs n) ⊆ Icc 0 T) :
    ∃ (ub : ℝ → V) (vb : ℝ → H),
      TendstoUniformlyOn (fun n => stek U (hs n)) ub atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => stek Vt (hs n)) vb atTop (Icc a b) ∧
      ContinuousOn ub (Icc a b) ∧ ContinuousOn vb (Icc a b) ∧
      (∀ᵐ t, t ∈ Icc a b → ub t = U t) ∧ (∀ᵐ t, t ∈ Icc a b → vb t = Vt t) := by
  have hC := window_cauchy hF hθ hcoer hS hab hsubab hs hs0 hlim hadm
  have hUC : UniformCauchySeqOn (fun n => stek U (hs n)) atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC (θ / 2 * (ε / 2) ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    have h0 := hN m hm n hn t ht
    rw [dist_eq_norm]
    have h1 : θ / 2 * ‖stek U (hs m) t - stek U (hs n) t‖ ^ 2 ≤ θ / 2 * (ε / 2) ^ 2 := by
      have := sq_nonneg ‖stek Vt (hs m) t - stek Vt (hs n) t‖; linarith
    have h2 : ‖stek U (hs m) t - stek U (hs n) t‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      le_of_mul_le_mul_left h1 (by positivity)
    have h3 : ‖_‖ ≤ ε / 2 := pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 h2
    linarith
  have hVC : UniformCauchySeqOn (fun n => stek Vt (hs n)) atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC ((ε / 2) ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    have h0 := hN m hm n hn t ht
    rw [dist_eq_norm]
    have h2 : ‖stek Vt (hs m) t - stek Vt (hs n) t‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have := mul_nonneg (by positivity : (0:ℝ) ≤ θ / 2) (sq_nonneg ‖stek U (hs m) t - stek U (hs n) t‖)
      linarith
    have h3 : ‖_‖ ≤ ε / 2 := pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 h2
    linarith
  have hlU : ∀ t ∈ Icc a b, ∃ x, Tendsto (fun n => stek U (hs n) t) atTop (𝓝 x) :=
    fun t ht => cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  have hlV : ∀ t ∈ Icc a b, ∃ x, Tendsto (fun n => stek Vt (hs n) t) atTop (𝓝 x) :=
    fun t ht => cauchySeq_tendsto_of_complete (hVC.cauchySeq ht)
  choose! ub hub using hlU
  choose! vb hvb using hlV
  have tU := hUC.tendstoUniformlyOn_of_tendsto hub
  have tV := hVC.tendstoUniformlyOn_of_tendsto hvb
  refine ⟨ub, vb, tU, tV, ?_, ?_, ?_, ?_⟩
  · exact tU.continuousOn (Frequently.of_forall fun n => (stek_cont hS.hUi _).continuousOn)
  · exact tV.continuousOn (Frequently.of_forall fun n => (stek_cont hS.hVi _).continuousOn)
  · exact limit_ae_eq hS.hU2 hS.hUm hS.hUi hs0 hlim hub
  · exact limit_ae_eq hS.hV2 hS.hVm hS.hVi hs0 hlim hvb

end lim2

end HypW

-- ===== ECEn =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

lemma l2_prod_int {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {F : ℝ → X}
    {G : ℝ → Y} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    Integrable (fun r => ‖F r‖ * ‖G r‖) volume := by
  have := hF.norm.integrable_mul hG.norm (p := 2) (q := 2)
  exact this

lemma cs_L2 {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {F : ℝ → X} {G : ℝ → Y}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) {a b : ℝ} (hab : a ≤ b) :
    ∫ r in a..b, ‖F r‖ * ‖G r‖ ≤ Real.sqrt (∫ r, ‖F r‖ ^ 2) * Real.sqrt (∫ r, ‖G r‖ ^ 2) := by
  refine (cs_interval hab hF.norm.integrable_sq.intervalIntegrable
    hG.norm.integrable_sq.intervalIntegrable (l2_prod_int hF hG).intervalIntegrable).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (interval_sq_le_whole hF hab))
    (Real.sqrt_le_sqrt (interval_sq_le_whole hG hab)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma memLp_intervalIntegrable {X : Type*} [NormedAddCommGroup X] {F : ℝ → X}
    (hF : MemLp F 2 volume) (a b : ℝ) : IntervalIntegrable (fun r => ‖F r‖) volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Ι a b)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [uIoc]; exact measure_Ioc_lt_top.ne
  exact ((hF.restrict (Ι a b)).integrable (by norm_num)).norm

/-- Monotonicity of interval integrals where the left side may fail to be integrable. -/
lemma int_le_of_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0

section fried
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
variable {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ}

/-- For a fixed vector, the difference quotient of the form converges to `A'` in `L¹`. -/
lemma fried_fixed (hF : FormHyp T M A A') {a b : ℝ} (hab : a ≤ b) (hsubab : Icc a b ⊆ Icc 0 T)
    {hs : ℕ → ℝ} (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0))
    (hadm : ∀ n, ∀ t ∈ Icc a b, uIcc t (t + hs n) ⊆ Icc 0 T) (x : V) :
    Tendsto (fun n => ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) atTop (𝓝 0) := by
  set f : ℝ → ℝ := (Icc 0 T).indicator (fun r => A' r x x) with hf
  have hfm : StronglyMeasurable f :=
    ((hF.hmeas x x).indicator measurableSet_Icc).stronglyMeasurable
  have hbd : ∀ r, ‖f r‖ ≤ |M| * ‖x‖ * ‖x‖ := by
    intro r
    by_cases hr : r ∈ Icc 0 T
    · simp only [hf, indicator_of_mem hr, Real.norm_eq_abs]
      exact (hF.hA'M r hr x x).trans (by gcongr; exact le_abs_self M)
    · simp only [hf, indicator_of_notMem hr, norm_zero]; positivity
  have hfi : Integrable f volume := by
    have : IntegrableOn (fun _ : ℝ => |M| * ‖x‖ * ‖x‖) (Icc 0 T) := integrableOn_const (by simp)
    refine (this.integrable_indicator measurableSet_Icc).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Icc 0 T
    · simp only [indicator_of_mem hr]; exact hbd r
    · simp [hf, indicator_of_notMem hr]
  have hf2 : MemLp f 2 volume := by
    refine memLp_two_iff_integrable_sq hfm.aestronglyMeasurable |>.2 ?_
    have : IntegrableOn (fun _ : ℝ => (|M| * ‖x‖ * ‖x‖) ^ 2) (Icc 0 T) := integrableOn_const (by simp)
    refine (this.integrable_indicator measurableSet_Icc).mono'
      (hfm.aestronglyMeasurable.pow 2) (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Icc 0 T
    · simp only [indicator_of_mem hr, Real.norm_eq_abs, abs_pow]
      rw [sq_abs]
      have := hbd r
      rw [Real.norm_eq_abs] at this
      calc f r ^ 2 = |f r| ^ 2 := (sq_abs _).symm
        _ ≤ (|M| * ‖x‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    · simp [hf, indicator_of_notMem hr]
  have hE := tendsto_E ℝ hf2 hfm hfi hs0 hlim
  -- identify the integrand
  have hid : ∀ n, ∀ r ∈ Icc a b,
      (hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x = stek f (hs n) r - f r := by
    intro n r hr
    have hsub := hadm n r hr
    have hrT := hsub left_mem_uIcc
    have hrhT := hsub right_mem_uIcc
    rw [hF.hftc x x r hrT (r + hs n) hrhT]
    simp only [stek, smul_eq_mul]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun ρ hρ => ?_
      simp only [hf, indicator_of_mem (hsub hρ)]
    · simp only [hf, indicator_of_mem (hsubab hr)]
  have hbound : ∀ n, ∫ r in a..b, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x| ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t, ‖stek f (hs n) t - f t‖ ^ 2) := by
    intro n
    have hm : MemLp (fun t => stek f (hs n) t - f t) 2 volume :=
      (stek_memLp hf2 hfm hfi (hs0 n)).1.sub hf2
    have h1 : ∫ r in a..b, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x| =
        ∫ r in a..b, ‖(fun _ : ℝ => (1:ℝ)) r‖ * ‖stek f (hs n) r - f r‖ := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hab] at hr
      simp only [norm_one, one_mul, Real.norm_eq_abs]
      rw [hid n r hr]
    rw [h1]
    have hc : IntervalIntegrable (fun r => ‖(fun _ : ℝ => (1:ℝ)) r‖ ^ 2) volume a b :=
      intervalIntegrable_const
    refine (cs_interval hab hc hm.norm.integrable_sq.intervalIntegrable
      (by simpa using memLp_intervalIntegrable hm a b)).trans ?_
    refine mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt (interval_sq_le_whole hm hab))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp [intervalIntegral.integral_const]
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)
    hbound ?_
  have := (Real.continuous_sqrt.tendsto 0).comp hE
  simpa using this.const_mul (Real.sqrt (b - a))

lemma dq_bound (hF : FormHyp T M A A') {r h : ℝ} (hh : h ≠ 0) (hr : r ∈ Icc 0 T)
    (hrh : r + h ∈ Icc 0 T) (x y : V) :
    |h⁻¹ * (A (r + h) x y - A r x y)| ≤ |M| * ‖x‖ * ‖y‖ := by
  rw [abs_mul, abs_inv]
  have := form_lip A A' hF.hA'M hF.hftc hr hrh x y
  rw [add_sub_cancel_left] at this
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  calc |A (r + h) x y - A r x y| ≤ M * |h| * ‖x‖ * ‖y‖ := this
    _ ≤ |M| * |h| * ‖x‖ * ‖y‖ := by gcongr; exact le_abs_self M
    _ = |h| * (|M| * ‖x‖ * ‖y‖) := by ring

lemma bilin_diff_bound {B : V →L[ℝ] V →L[ℝ] ℝ} {K : ℝ}
    (hB : ∀ x y, |B x y| ≤ K * ‖x‖ * ‖y‖) (u f : V) :
    |B u u - B f f| ≤ K * (‖u - f‖ * ‖u‖ + ‖f‖ * ‖u - f‖) := by
  have e : B u u - B f f = B (u - f) u + B f (u - f) := by
    simp only [map_sub, sub_apply]; ring
  rw [e]
  calc |B (u - f) u + B f (u - f)| ≤ |B (u - f) u| + |B f (u - f)| := abs_add_le _ _
    _ ≤ K * ‖u - f‖ * ‖u‖ + K * ‖f‖ * ‖u - f‖ := add_le_add (hB _ _) (hB _ _)
    _ = K * (‖u - f‖ * ‖u‖ + ‖f‖ * ‖u - f‖) := by ring

set_option maxHeartbeats 1000000 in
theorem friedrichs (hF : FormHyp T M A A') {U : ℝ → V} (hU2 : MemLp U 2 volume) {a b : ℝ}
    (hab : a ≤ b) (hsubab : Icc a b ⊆ Icc 0 T)
    {hs : ℕ → ℝ} (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0))
    (hadm : ∀ n, ∀ t ∈ Icc a b, uIcc t (t + hs n) ⊆ Icc 0 T) :
    Tendsto (fun n => ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set NU := Real.sqrt (∫ r, ‖U r‖ ^ 2) with hNU
  have hNU0 : 0 ≤ NU := Real.sqrt_nonneg _
  set δ := min 1 (ε / (8 * (|M| + 1) * (NU + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨φ, hφU, hφ2⟩ := hU2.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.ofReal_pos.2 hδ0).ne'
  have hUφ : MemLp (fun r => U r - φ r) 2 volume := hU2.sub hφ2
  set Dφ := Real.sqrt (∫ r, ‖U r - φ r‖ ^ 2) with hDφ
  have hDφ0 : 0 ≤ Dφ := Real.sqrt_nonneg _
  have hDφδ : Dφ ≤ δ := by
    have e := int_sq_eq hUφ
    have : (eLpNorm (fun r => U r - φ r) 2 volume).toReal ≤ δ := by
      have h1 : eLpNorm (fun r => U r - φ r) 2 volume ≤ ENNReal.ofReal δ := hφU.le
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal hδ0.le] at this
    rw [hDφ, e, Real.sqrt_sq ENNReal.toReal_nonneg]
    exact this
  have hφn : Real.sqrt (∫ r, ‖φ r‖ ^ 2) ≤ NU + δ := by
    have h1 : eLpNorm (fun r => φ r) 2 volume ≤ eLpNorm U 2 volume +
        eLpNorm (fun r => U r - φ r) 2 volume := by
      have : (fun r => φ r) = fun r => U r - (U r - φ r) := by funext r; abel
      rw [this]
      exact eLpNorm_sub_le hU2.1 hUφ.1 (by norm_num)
    rw [int_sq_eq hφ2, Real.sqrt_sq ENNReal.toReal_nonneg]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hU2.2.ne, hUφ.2.ne⟩) h1
    rw [ENNReal.toReal_add hU2.2.ne hUφ.2.ne] at h2
    have e1 : (eLpNorm U 2 volume).toReal = NU := by
      rw [hNU, int_sq_eq hU2, Real.sqrt_sq ENNReal.toReal_nonneg]
    have e2 : (eLpNorm (fun r => U r - φ r) 2 volume).toReal = Dφ := by
      rw [hDφ, int_sq_eq hUφ, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [e1, e2] at h2
    linarith
  -- the finite-range part
  have hfin : Tendsto (fun n => ∑ x ∈ φ.range, ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) atTop (𝓝 0) := by
    have := tendsto_finset_sum φ.range (fun x _ => fried_fixed hF hab hsubab hs0 hlim hadm x)
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hfin (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero] at hNn ⊢
  have hint_x : ∀ x : V, IntervalIntegrable
      (fun r => |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) volume a b := by
    intro x
    have hc : ContinuousOn (fun r => (hs n)⁻¹ * (A (r + hs n) x x - A r x x)) (Icc a b) := by
      have h1 := form_lip_cont A A' hF.hA'M hF.hftc x x
      have h2 : ContinuousOn (fun r => A (r + hs n) x x) (Icc a b) :=
        h1.comp (continuous_id.add continuous_const).continuousOn
          (fun r hr => (hadm n r hr) right_mem_uIcc)
      exact continuousOn_const.mul (h2.sub (h1.mono hsubab))
    have hA' : IntegrableOn (fun r => A' r x x) (Icc a b) := by
      refine Measure.integrableOn_of_bounded (M := M * ‖x‖ * ‖x‖) (by simp)
        (hF.hmeas x x).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_eq_abs]; exact hF.hA'M r (hsubab hr) x x
    have : IntegrableOn (fun r => (hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x) (Icc a b) :=
      (hc.integrableOn_Icc).sub hA'
    refine IntegrableOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]; exact this.abs
  have hsumint : IntervalIntegrable (fun r => ∑ x ∈ φ.range,
      |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) volume a b := by
    have := IntervalIntegrable.sum φ.range fun x _ => hint_x x
    have e : (fun r => ∑ x ∈ φ.range, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) =
        ∑ x ∈ φ.range, (fun r => |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) := by
      ext r; simp [Finset.sum_apply]
    rw [e]; exact this
  have hP1 := l2_prod_int hUφ hU2
  have hP2 := l2_prod_int hφ2 hUφ
  have hR : IntervalIntegrable (fun r => 2 * |M| * (‖U r - φ r‖ * ‖U r‖ + ‖φ r‖ * ‖U r - φ r‖) +
      ∑ x ∈ φ.range, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) volume a b :=
    ((hP1.intervalIntegrable.add hP2.intervalIntegrable).const_mul _).add hsumint
  have hmain : ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)| ≤
      ∫ r in a..b, (2 * |M| * (‖U r - φ r‖ * ‖U r‖ + ‖φ r‖ * ‖U r - φ r‖) +
        ∑ x ∈ φ.range, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) := by
    refine int_le_of_le hab hR (fun r _ => by positivity) fun r hr => ?_
    have hsub := hadm n r hr
    have hrT := hsub left_mem_uIcc
    have hrhT := hsub right_mem_uIcc
    set D : V →L[ℝ] V →L[ℝ] ℝ := (hs n)⁻¹ • (A (r + hs n) - A r) with hD
    have hDapp : ∀ x y, D x y = (hs n)⁻¹ * (A (r + hs n) x y - A r x y) := by
      intro x y; simp [hD, smul_eq_mul]
    have hDb : ∀ x y, |D x y| ≤ |M| * ‖x‖ * ‖y‖ := fun x y => by
      rw [hDapp]; exact dq_bound hF (hs0 n) hrT hrhT x y
    have hA'b : ∀ x y, |A' r x y| ≤ |M| * ‖x‖ * ‖y‖ := fun x y =>
      (hF.hA'M r hrT x y).trans (by gcongr; exact le_abs_self M)
    have e1 := bilin_diff_bound hDb (U r) (φ r)
    have e2 := bilin_diff_bound hA'b (U r) (φ r)
    have e3 : |D (φ r) (φ r) - A' r (φ r) (φ r)| ≤ ∑ x ∈ φ.range,
        |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x| := by
      rw [hDapp]
      exact Finset.single_le_sum (f := fun x => |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|)
        (fun x _ => abs_nonneg _) (φ.mem_range_self r)
    rw [← hDapp]
    calc |D (U r) (U r) - A' r (U r) (U r)|
        = |(D (U r) (U r) - D (φ r) (φ r)) + (D (φ r) (φ r) - A' r (φ r) (φ r)) +
            (A' r (φ r) (φ r) - A' r (U r) (U r))| := by ring_nf
      _ ≤ |D (U r) (U r) - D (φ r) (φ r)| + |D (φ r) (φ r) - A' r (φ r) (φ r)| +
            |A' r (φ r) (φ r) - A' r (U r) (U r)| := abs_add_three _ _ _
      _ ≤ _ := by rw [abs_sub_comm (A' r (φ r) (φ r))]; linarith
  have hsplit : ∫ r in a..b, (2 * |M| * (‖U r - φ r‖ * ‖U r‖ + ‖φ r‖ * ‖U r - φ r‖) +
        ∑ x ∈ φ.range, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x|) =
      2 * |M| * ((∫ r in a..b, ‖U r - φ r‖ * ‖U r‖) + ∫ r in a..b, ‖φ r‖ * ‖U r - φ r‖) +
        ∑ x ∈ φ.range, ∫ r in a..b, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x| := by
    rw [intervalIntegral.integral_add ((hP1.intervalIntegrable.add hP2.intervalIntegrable).const_mul _)
      hsumint, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hP1.intervalIntegrable hP2.intervalIntegrable,
      intervalIntegral.integral_finsetSum fun x _ => hint_x x]
  have c1 := cs_L2 hUφ hU2 hab
  have c2 := cs_L2 hφ2 hUφ hab
  rw [← hNU, ← hDφ] at c1
  rw [← hDφ] at c2
  have hpart : 2 * |M| * ((∫ r in a..b, ‖U r - φ r‖ * ‖U r‖) + ∫ r in a..b, ‖φ r‖ * ‖U r - φ r‖) ≤
      ε / 2 := by
    have h1 : (∫ r in a..b, ‖U r - φ r‖ * ‖U r‖) + ∫ r in a..b, ‖φ r‖ * ‖U r - φ r‖ ≤
        Dφ * NU + (NU + δ) * Dφ :=
      add_le_add c1 (c2.trans (mul_le_mul_of_nonneg_right hφn hDφ0))
    have h2 : Dφ * NU + (NU + δ) * Dφ ≤ δ * (2 * (NU + 1)) := by nlinarith
    have h3 : 2 * |M| * (δ * (2 * (NU + 1))) ≤ ε / 2 := by
      have : δ ≤ ε / (8 * (|M| + 1) * (NU + 1)) := min_le_right _ _
      have hpos : 0 < 8 * (|M| + 1) * (NU + 1) := by positivity
      rw [le_div_iff₀ hpos] at this
      nlinarith [abs_nonneg M]
    have hM0 : 0 ≤ 2 * |M| := by positivity
    calc _ ≤ 2 * |M| * (Dφ * NU + (NU + δ) * Dφ) := mul_le_mul_of_nonneg_left h1 hM0
      _ ≤ 2 * |M| * (δ * (2 * (NU + 1))) := mul_le_mul_of_nonneg_left h2 hM0
      _ ≤ ε / 2 := h3
  have hnn : 0 ≤ ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)| :=
    intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hnn]
  have hsum0 : 0 ≤ ∑ x ∈ φ.range, ∫ r in a..b, |(hs n)⁻¹ * (A (r + hs n) x x - A r x x) - A' r x x| :=
    Finset.sum_nonneg fun x _ => intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hsum0] at hNn
  linarith

end fried

end HypW

-- ===== ECEn2 =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section en2
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : V →L[ℝ] H} {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {U : ℝ → V} {Vt : ℝ → H}
  {Z : ℝ → StrongDual ℝ V} {Fx : ℝ → H} {Ub : ℝ → H} {Wb : ℝ → StrongDual ℝ V}

lemma stek_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → X} (hF2 : MemLp F 2 volume) (hFm : StronglyMeasurable F) (hFi : Integrable F volume)
    {h : ℝ} (hh : h ≠ 0) : ∫ t, ‖stek F h t‖ ^ 2 ≤ ∫ t, ‖F t‖ ^ 2 := by
  obtain ⟨m1, l1⟩ := stek_memLp hF2 hFm hFi hh
  rw [int_sq_eq m1, int_sq_eq hF2]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hF2.2.ne l1) 2

lemma tendsto_trans {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → X}
    (hF2 : MemLp F 2 volume) {hs : ℕ → ℝ} (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖F (t + hs n) - F t‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have h1 := trans_small hF2 (Real.sqrt_pos.2 hε2)
  have h2 := hlim.eventually h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun n hn => ?_⟩
  have hm : MemLp (fun t => F (t + hs n) - F t) 2 volume := (memLp_shift hF2 (hs n)).sub hF2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), int_sq_eq hm]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
  have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg this 2
  rw [Real.sq_sqrt hε2.le] at h3
  linarith

lemma gdiff_pt (hF : FormHyp T M A A') {h r : ℝ} (hh : h ≠ 0) (hr : r ∈ Icc 0 T)
    (hrh : r + h ∈ Icc 0 T) (P u uh : V) (π G v f : H) :
    |(2 * inner ℝ G π - A' r P P + 2 * (h⁻¹ * (A (r + h) uh P - A r uh P))) -
        (2 * inner ℝ f v + A' r u u)| ≤
      2 * (‖G - f‖ * ‖π‖ + ‖f‖ * ‖π - v‖) + |M| * (‖P - u‖ * ‖P‖ + ‖u‖ * ‖P - u‖) +
      2 * (|M| * ‖uh - u‖ * ‖P‖ + |M| * ‖u‖ * ‖P - u‖) +
      2 * |h⁻¹ * (A (r + h) u u - A r u u) - A' r u u| := by
  set D : V →L[ℝ] V →L[ℝ] ℝ := h⁻¹ • (A (r + h) - A r) with hD
  have hDapp : ∀ x y, D x y = h⁻¹ * (A (r + h) x y - A r x y) := by
    intro x y; simp [hD, smul_eq_mul]
  have hDb : ∀ x y, |D x y| ≤ |M| * ‖x‖ * ‖y‖ := fun x y => by
    rw [hDapp]; exact dq_bound hF hh hr hrh x y
  have hA'b : ∀ x y, |A' r x y| ≤ |M| * ‖x‖ * ‖y‖ := fun x y =>
    (hF.hA'M r hr x y).trans (by gcongr; exact le_abs_self M)
  rw [← hDapp, ← hDapp]
  have e1 : inner ℝ G π - inner ℝ f v = inner ℝ (G - f) π + inner ℝ f (π - v) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have b1 : |inner ℝ G π - inner ℝ f v| ≤ ‖G - f‖ * ‖π‖ + ‖f‖ * ‖π - v‖ := by
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have b2 := bilin_diff_bound hA'b P u
  have e3 : D uh P - A' r u u = D (uh - u) P + D u (P - u) + (D u u - A' r u u) := by
    simp only [map_sub, sub_apply]; ring
  have b3 : |D uh P - A' r u u| ≤ |M| * ‖uh - u‖ * ‖P‖ + |M| * ‖u‖ * ‖P - u‖ +
      |D u u - A' r u u| := by
    rw [e3]
    exact (abs_add_three _ _ _).trans (by linarith [hDb (uh - u) P, hDb u (P - u)])
  have e4 : (2 * inner ℝ G π - A' r P P + 2 * D uh P) - (2 * inner ℝ f v + A' r u u) =
      2 * (inner ℝ G π - inner ℝ f v) - (A' r P P - A' r u u) + 2 * (D uh P - A' r u u) := by ring
  rw [e4]
  have t1 := abs_sub (2 * (inner ℝ G π - inner ℝ f v)) (A' r P P - A' r u u)
  have t2 := abs_add_le (2 * (inner ℝ G π - inner ℝ f v) - (A' r P P - A' r u u))
    (2 * (D uh P - A' r u u))
  have h2a : |2 * (inner ℝ G π - inner ℝ f v)| = 2 * |inner ℝ G π - inner ℝ f v| := by
    rw [abs_mul, abs_two]
  have h2b : |2 * (D uh P - A' r u u)| = 2 * |D uh P - A' r u u| := by
    rw [abs_mul, abs_two]
  rw [h2a] at t1
  rw [h2b] at t2
  linarith [b1, b2, b3]

lemma int_sum7 {a b : ℝ} {f1 f2 f3 f4 f5 f6 f7 : ℝ → ℝ} (c1 c2 c3 c4 c5 c6 c7 : ℝ)
    (i1 : IntervalIntegrable f1 volume a b) (i2 : IntervalIntegrable f2 volume a b)
    (i3 : IntervalIntegrable f3 volume a b) (i4 : IntervalIntegrable f4 volume a b)
    (i5 : IntervalIntegrable f5 volume a b) (i6 : IntervalIntegrable f6 volume a b)
    (i7 : IntervalIntegrable f7 volume a b) :
    ∫ r in a..b, (c1 * f1 r + c2 * f2 r + c3 * f3 r + c4 * f4 r + c5 * f5 r + c6 * f6 r +
      c7 * f7 r) =
    c1 * (∫ r in a..b, f1 r) + c2 * (∫ r in a..b, f2 r) + c3 * (∫ r in a..b, f3 r) +
      c4 * (∫ r in a..b, f4 r) + c5 * (∫ r in a..b, f5 r) + c6 * (∫ r in a..b, f6 r) +
      c7 * (∫ r in a..b, f7 r) := by
  have j1 := i1.const_mul c1; have j2 := i2.const_mul c2; have j3 := i3.const_mul c3
  have j4 := i4.const_mul c4; have j5 := i5.const_mul c5; have j6 := i6.const_mul c6
  have j7 := i7.const_mul c7
  rw [intervalIntegral.integral_add (((((j1.add j2).add j3).add j4).add j5).add j6) j7,
    intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
    intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
    intervalIntegral.integral_add ((j1.add j2).add j3) j4,
    intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2]
  simp only [intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1000000 in
theorem window_energy (hF : FormHyp T M A A') (hS : SolHyp ι T A U Vt Z Fx Ub Wb) {a b : ℝ}
    (hab : a < b) (hsubab : Icc a b ⊆ Icc 0 T)
    (hs : ℕ → ℝ) (hs0 : ∀ n, hs n ≠ 0) (hlim : Tendsto hs atTop (𝓝 0))
    (hadm : ∀ n, ∀ t ∈ Icc a b, uIcc t (t + hs n) ⊆ Icc 0 T) {ub : ℝ → V} {vb : ℝ → H}
    (hU : ∀ t ∈ Icc a b, Tendsto (fun n => stek U (hs n) t) atTop (𝓝 (ub t)))
    (hV : ∀ t ∈ Icc a b, Tendsto (fun n => stek Vt (hs n) t) atTop (𝓝 (vb t))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖vb t‖ ^ 2 + A t (ub t) (ub t) =
      ‖vb s‖ ^ 2 + A s (ub s) (ub s) +
        ∫ r in s..t, (2 * inner ℝ (Fx r) (Vt r) + A' r (U r) (U r)) := by
  intro s hsI t htI
  have hT : 0 ≤ T := (hsubab ⟨le_rfl, hab.le⟩).1.trans (hsubab ⟨le_rfl, hab.le⟩).2
  have hLi := Lam_integrable hF hT hS.hUi
  set L := Lam A T U with hL
  -- per-n energy formula
  have hEF := fun n => energy_formula ι A A' hF.hAM hF.hA'M hF.hsymm hF.hmeas hF.hftc hab.le hsubab
    (stek_isPrim hS.hUi (hs n) a b) (stek_isPrim hS.hVi (hs n) a b)
    (stek_isPrim hLi (hs n) a b) (tuple_rel1 hS (hadm n)) (tuple_rel2 hF hS (hadm n))
  set g : ℕ → ℝ → ℝ := fun n r => 2 * inner ℝ (stek Fx (hs n) r) (stek Vt (hs n) r) -
    A' r (stek U (hs n) r) (stek U (hs n) r) +
    2 * (((hs n)⁻¹ • (L (r + hs n) - L r)) (stek U (hs n) r) -
      A r ((hs n)⁻¹ • (U (r + hs n) - U r)) (stek U (hs n) r)) with hg
  set gi : ℝ → ℝ := fun r => 2 * inner ℝ (Fx r) (Vt r) + A' r (U r) (U r) with hgi
  have hgint : ∀ n, IntervalIntegrable (g n) volume a b := fun n => (hEF n).1
  -- integrability of the limit integrand
  have hgiint : IntervalIntegrable gi volume a b := by
    have i1 : Integrable (fun r => inner ℝ (Fx r) (Vt r)) volume := by
      have := l2_prod_int hS.hF2 hS.hV2
      refine this.mono' (hS.hFm.aestronglyMeasurable.inner hS.hVm.aestronglyMeasurable)
        (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    have i2 : IntegrableOn (fun r => A' r (U r) (U r)) (Icc a b) := by
      have hm := aesm_cara A' hF.hmeas (μ := volume.restrict (Icc a b))
        hS.hUm.aestronglyMeasurable hS.hUm.aestronglyMeasurable
      refine (hS.hU2.norm.integrable_sq.const_mul |M|).integrableOn.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_eq_abs]
      refine (hF.hA'M r (hsubab hr) _ _).trans ?_
      have := le_abs_self M
      calc M * ‖U r‖ * ‖U r‖ ≤ |M| * ‖U r‖ * ‖U r‖ := by gcongr
        _ = |M| * ‖U r‖ ^ 2 := by ring
    refine ((i1.const_mul 2).intervalIntegrable).add ?_
    exact (i2.mono_set (by rw [uIcc_of_le hab.le])).intervalIntegrable
  -- L¹ convergence of the integrands
  set NU := Real.sqrt (∫ r, ‖U r‖ ^ 2) with hNU
  set NV := Real.sqrt (∫ r, ‖Vt r‖ ^ 2) with hNV
  set NF := Real.sqrt (∫ r, ‖Fx r‖ ^ 2) with hNF
  set E1 : ℕ → ℝ := fun n => ∫ r, ‖stek U (hs n) r - U r‖ ^ 2 with hE1
  set E2 : ℕ → ℝ := fun n => ∫ r, ‖stek Vt (hs n) r - Vt r‖ ^ 2 with hE2
  set E3 : ℕ → ℝ := fun n => ∫ r, ‖stek Fx (hs n) r - Fx r‖ ^ 2 with hE3
  set Eτ : ℕ → ℝ := fun n => ∫ r, ‖U (r + hs n) - U r‖ ^ 2 with hEτ
  set Fr : ℕ → ℝ := fun n => ∫ r in a..b,
      |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)| with hFr
  have tE1 : Tendsto E1 atTop (𝓝 0) := tendsto_E V hS.hU2 hS.hUm hS.hUi hs0 hlim
  have tE2 : Tendsto E2 atTop (𝓝 0) := tendsto_E H hS.hV2 hS.hVm hS.hVi hs0 hlim
  have tE3 : Tendsto E3 atTop (𝓝 0) := tendsto_E H hS.hF2 hS.hFm hS.hFi hs0 hlim
  have tEτ : Tendsto Eτ atTop (𝓝 0) := tendsto_trans hS.hU2 hlim
  have tFr : Tendsto Fr atTop (𝓝 0) := friedrichs hF hS.hU2 hab.le hsubab hs0 hlim hadm
  set β : ℕ → ℝ := fun n => 2 * (Real.sqrt (E3 n) * NV) + 2 * (NF * Real.sqrt (E2 n)) +
    |M| * (Real.sqrt (E1 n) * NU) + |M| * (NU * Real.sqrt (E1 n)) +
    2 * |M| * (Real.sqrt (Eτ n) * NU) + 2 * |M| * (NU * Real.sqrt (E1 n)) + 2 * Fr n with hβ
  have tβ : Tendsto β atTop (𝓝 0) := by
    have s1 := (Real.continuous_sqrt.tendsto 0).comp tE1
    have s2 := (Real.continuous_sqrt.tendsto 0).comp tE2
    have s3 := (Real.continuous_sqrt.tendsto 0).comp tE3
    have s4 := (Real.continuous_sqrt.tendsto 0).comp tEτ
    simp only [Real.sqrt_zero] at s1 s2 s3 s4
    have := (((((((s3.mul_const NV).const_mul 2).add ((s2.const_mul NF).const_mul 2)).add
      ((s1.mul_const NU).const_mul |M|)).add ((s1.const_mul NU).const_mul |M|)).add
      ((s4.mul_const NU).const_mul (2 * |M|))).add ((s1.const_mul NU).const_mul (2 * |M|))).add
      (tFr.const_mul 2)
    simpa [hβ, Function.comp_def] using this
  have hΔ : ∀ n, ∫ r in a..b, |g n r - gi r| ≤ β n := by
    intro n
    have hm1 : MemLp (fun r => stek U (hs n) r - U r) 2 volume :=
      (stek_memLp hS.hU2 hS.hUm hS.hUi (hs0 n)).1.sub hS.hU2
    have hm2 : MemLp (fun r => stek Vt (hs n) r - Vt r) 2 volume :=
      (stek_memLp hS.hV2 hS.hVm hS.hVi (hs0 n)).1.sub hS.hV2
    have hm3 : MemLp (fun r => stek Fx (hs n) r - Fx r) 2 volume :=
      (stek_memLp hS.hF2 hS.hFm hS.hFi (hs0 n)).1.sub hS.hF2
    have hmτ : MemLp (fun r => U (r + hs n) - U r) 2 volume := (memLp_shift hS.hU2 (hs n)).sub hS.hU2
    have hmP := (stek_memLp hS.hU2 hS.hUm hS.hUi (hs0 n)).1
    have hmπ := (stek_memLp hS.hV2 hS.hVm hS.hVi (hs0 n)).1
    -- the bound function
    have hFrint : IntervalIntegrable (fun r =>
        |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)|) volume a b := by
      rw [intervalIntegrable_iff]
      have hsub' : Ι a b ⊆ Icc a b := by
        rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self
      have hA1 : AEStronglyMeasurable (fun r => A (r + hs n) (U r) (U r))
          (volume.restrict (Ι a b)) := by
        have := aesm_cara (fun r => clampF A hT (r + hs n))
          (fun x y => (clampF_meas A A' hT hF.hA'M hF.hftc x y).comp (measurable_id.add_const _))
          (μ := volume.restrict (Ι a b)) hS.hUm.aestronglyMeasurable hS.hUm.aestronglyMeasurable
        refine this.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        simp only [clampF_eq A hT ((hadm n r (hsub' hr)) right_mem_uIcc)]
      have hA2 := form_aesm A A' hT hF.hA'M hF.hftc measurableSet_uIoc (hsub'.trans hsubab)
        hS.hUm.aestronglyMeasurable hS.hUm.aestronglyMeasurable
      have hA3 := aesm_cara A' hF.hmeas (μ := volume.restrict (Ι a b))
        hS.hUm.aestronglyMeasurable hS.hUm.aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun r =>
          |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)|)
          (volume.restrict (Ι a b)) :=
        ((aestronglyMeasurable_const.mul (hA1.sub hA2)).sub hA3).norm
      refine (hS.hU2.norm.integrable_sq.const_mul (2 * |M|)).integrableOn.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      have hrab : r ∈ Icc a b := hsub' hr
      have hsub := hadm n r hrab
      have d1 := dq_bound hF (hs0 n) (hsub left_mem_uIcc) (hsub right_mem_uIcc) (U r) (U r)
      have d2 := (hF.hA'M r (hsubab hrab) (U r) (U r)).trans
        (by gcongr; exact le_abs_self M : M * ‖U r‖ * ‖U r‖ ≤ |M| * ‖U r‖ * ‖U r‖)
      rw [Real.norm_eq_abs, abs_abs]
      calc _ ≤ |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r))| + |A' r (U r) (U r)| :=
            abs_sub _ _
        _ ≤ |M| * ‖U r‖ * ‖U r‖ + |M| * ‖U r‖ * ‖U r‖ := add_le_add d1 d2
        _ = 2 * |M| * ‖U r‖ ^ 2 := by ring
    have hBint : IntervalIntegrable (fun r =>
        2 * (‖stek Fx (hs n) r - Fx r‖ * ‖stek Vt (hs n) r‖) +
        2 * (‖Fx r‖ * ‖stek Vt (hs n) r - Vt r‖) +
        |M| * (‖stek U (hs n) r - U r‖ * ‖stek U (hs n) r‖) +
        |M| * (‖U r‖ * ‖stek U (hs n) r - U r‖) +
        2 * |M| * (‖U (r + hs n) - U r‖ * ‖stek U (hs n) r‖) +
        2 * |M| * (‖U r‖ * ‖stek U (hs n) r - U r‖) +
        2 * |(hs n)⁻¹ * (A (r + hs n) (U r) (U r) - A r (U r) (U r)) - A' r (U r) (U r)|)
        volume a b := by
      have j1 := (l2_prod_int hm3 hmπ).intervalIntegrable.const_mul (2:ℝ) (a := a) (b := b)
      have j2 := (l2_prod_int hS.hF2 hm2).intervalIntegrable.const_mul (2:ℝ) (a := a) (b := b)
      have j3 := (l2_prod_int hm1 hmP).intervalIntegrable.const_mul |M| (a := a) (b := b)
      have j4 := (l2_prod_int hS.hU2 hm1).intervalIntegrable.const_mul |M| (a := a) (b := b)
      have j5 := (l2_prod_int hmτ hmP).intervalIntegrable.const_mul (2 * |M|) (a := a) (b := b)
      have j6 := (l2_prod_int hS.hU2 hm1).intervalIntegrable.const_mul (2 * |M|) (a := a) (b := b)
      have j7 := hFrint.const_mul (2:ℝ)
      exact (((((j1.add j2).add j3).add j4).add j5).add j6).add j7
    refine (int_le_of_le hab.le hBint (fun r _ => by positivity) fun r hr => ?_).trans ?_
    · -- pointwise
      have hsub := hadm n r hr
      have hrT := hsub left_mem_uIcc
      have hrhT := hsub right_mem_uIcc
      have eK : ((hs n)⁻¹ • (L (r + hs n) - L r)) (stek U (hs n) r) -
          A r ((hs n)⁻¹ • (U (r + hs n) - U r)) (stek U (hs n) r) =
          (hs n)⁻¹ * (A (r + hs n) (U (r + hs n)) (stek U (hs n) r) -
            A r (U (r + hs n)) (stek U (hs n) r)) := by
        rw [← sub_apply, hL, stek_K_eq hrT hrhT]
      have := gdiff_pt hF (hs0 n) hrT hrhT (stek U (hs n) r) (U r) (U (r + hs n))
        (stek Vt (hs n) r) (stek Fx (hs n) r) (Vt r) (Fx r)
      simp only [hg, hgi, eK]
      refine this.trans (le_of_eq ?_)
      ring
    · -- integrate the bound
      rw [int_sum7 2 2 |M| |M| (2 * |M|) (2 * |M|) 2
        (l2_prod_int hm3 hmπ).intervalIntegrable (l2_prod_int hS.hF2 hm2).intervalIntegrable
        (l2_prod_int hm1 hmP).intervalIntegrable (l2_prod_int hS.hU2 hm1).intervalIntegrable
        (l2_prod_int hmτ hmP).intervalIntegrable (l2_prod_int hS.hU2 hm1).intervalIntegrable hFrint]
      have hπb : Real.sqrt (∫ r, ‖stek Vt (hs n) r‖ ^ 2) ≤ NV :=
        Real.sqrt_le_sqrt (stek_sq_le hS.hV2 hS.hVm hS.hVi (hs0 n))
      have hPb : Real.sqrt (∫ r, ‖stek U (hs n) r‖ ^ 2) ≤ NU :=
        Real.sqrt_le_sqrt (stek_sq_le hS.hU2 hS.hUm hS.hUi (hs0 n))
      have c1 := (cs_L2 hm3 hmπ hab.le).trans
        (mul_le_mul_of_nonneg_left hπb (Real.sqrt_nonneg _))
      have c2 := cs_L2 hS.hF2 hm2 hab.le
      have c3 := (cs_L2 hm1 hmP hab.le).trans
        (mul_le_mul_of_nonneg_left hPb (Real.sqrt_nonneg _))
      have c4 := cs_L2 hS.hU2 hm1 hab.le
      have c5 := (cs_L2 hmτ hmP hab.le).trans
        (mul_le_mul_of_nonneg_left hPb (Real.sqrt_nonneg _))
      have hM0 := abs_nonneg M
      simp only [hβ]
      gcongr
  -- convergence of the integrals over [s, t]
  have hconv : Tendsto (fun n => ∫ r in s..t, g n r) atTop (𝓝 (∫ r in s..t, gi r)) := by
    have hsub : uIcc s t ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hsI htI
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tβ
    rw [← intervalIntegral.integral_sub ((hgint n).mono_set hsub) (hgiint.mono_set hsub)]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    refine le_trans ?_ (hΔ n)
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun r => norm_nonneg _) ?_
    · have := ((hgint n).sub hgiint).norm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at this
      simpa [Real.norm_eq_abs] using this
    · refine Eventually.of_forall fun r hr => ?_
      have := uIoc_subset_uIcc hr
      have h2 := hsub this
      rw [uIcc_of_le hab.le] at h2
      rcases le_total s t with hst | hst
      · rw [uIoc_of_le hst] at hr; exact ⟨hsI.1.trans_lt hr.1, hr.2.trans htI.2⟩
      · rw [uIoc_of_ge hst] at hr; exact ⟨htI.1.trans_lt hr.1, hr.2.trans hsI.2⟩
  -- commutator terms vanish
  have hQ : ∀ x ∈ Icc a b, Tendsto (fun n => A x (stek U (hs n) x) (stek U (hs n) x) -
      stek L (hs n) x (stek U (hs n) x)) atTop (𝓝 0) := by
    intro x hx
    have hnorm : Tendsto (fun n => ‖stek U (hs n) x‖) atTop (𝓝 ‖ub x‖) := (hU x hx).norm
    have hsq : Tendsto (fun n => Real.sqrt |hs n|) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.comp continuous_abs).tendsto 0).comp hlim
      simpa [Function.comp_def] using this
    have hb := ((hnorm.mul hsq).const_mul |M|).mul_const NU
    simp only [mul_zero, zero_mul] at hb
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [Real.norm_eq_abs, ← sub_apply]
    have := stek_C_bound hF hS.hUi (hs0 n) (hadm n x hx) (stek U (hs n) x)
    rw [← hL] at this
    refine this.trans ?_
    have h2 := int_uIoc_le_sqrt hS.hU2 hS.hUi x (hs n)
    calc |M| * ‖stek U (hs n) x‖ * ∫ r in Ι x (x + hs n), ‖U r‖
        ≤ |M| * ‖stek U (hs n) x‖ * (Real.sqrt |hs n| * NU) := by gcongr
      _ = |M| * (‖stek U (hs n) x‖ * Real.sqrt |hs n|) * NU := by ring
  -- convergence of the energies
  have hEn : ∀ x ∈ Icc a b, Tendsto (fun n => ‖stek Vt (hs n) x‖ ^ 2 +
      A x (stek U (hs n) x) (stek U (hs n) x)) atTop (𝓝 (‖vb x‖ ^ 2 + A x (ub x) (ub x))) := by
    intro x hx
    have h1 := ((hV x hx).norm).pow 2
    have h2 : Tendsto (fun n => A x (stek U (hs n) x) (stek U (hs n) x)) atTop
        (𝓝 (A x (ub x) (ub x))) :=
      ((A x).continuous₂.tendsto (ub x, ub x)).comp ((hU x hx).prodMk_nhds (hU x hx))
    exact h1.add h2
  -- the identity for each n
  have hid : ∀ n, ‖stek Vt (hs n) t‖ ^ 2 + A t (stek U (hs n) t) (stek U (hs n) t) =
      (‖stek Vt (hs n) s‖ ^ 2 + A s (stek U (hs n) s) (stek U (hs n) s)) -
        2 * (A s (stek U (hs n) s) (stek U (hs n) s) - stek L (hs n) s (stek U (hs n) s)) +
        (∫ r in s..t, g n r) +
        2 * (A t (stek U (hs n) t) (stek U (hs n) t) - stek L (hs n) t (stek U (hs n) t)) := by
    intro n
    have := (hEF n).2 s hsI t htI
    rw [this]; ring
  have hlimR := (((hEn s hsI).sub ((hQ s hsI).const_mul 2)).add hconv).add ((hQ t htI).const_mul 2)
  simp only [mul_zero, sub_zero, add_zero] at hlimR
  exact tendsto_nhds_unique (hEn t htI) (hlimR.congr fun n => (hid n).symm)

end en2

end HypW

-- ===== ECFinal =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

open HunterPDE.Hyperbolic

section vdbr
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem vec_dbr (ℓ : ℕ → StrongDual ℝ X) (hsep : ∀ x, (∀ k, ℓ k x = 0) → x = 0)
    {T : ℝ} (hT : 0 < T) {Φ ψ : ℝ → X} (hd : HasWeakTimeDeriv T Φ ψ)
    (hΦ : IntegrableOn Φ (Ioo 0 T)) (hψ : IntegrableOn ψ (Ioo 0 T)) :
    ∃ c : X, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Φ t = c + ∫ s in (0:ℝ)..t, ψ s := by
  have hψI : IntegrableOn ψ (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hψ)
  have hPc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, ψ s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := ψ) (a := 0) (b := T)
      (by rw [uIcc_of_le hT.le]; exact hψI)
    rwa [uIcc_of_le hT.le] at this
  have hPi : IntegrableOn (fun t => ∫ s in (0:ℝ)..t, ψ s) (Ioo 0 T) :=
    hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set R : ℝ → X := fun t => Φ t - ∫ s in (0:ℝ)..t, ψ s with hR
  have hRi : IntegrableOn R (Ioo 0 T) := hΦ.sub hPi
  set c : X := T⁻¹ • ∫ t in Ioo 0 T, R t with hc
  refine ⟨c, ?_⟩
  have hk : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ℓ k (R t) = ℓ k c := by
    intro k
    obtain ⟨C, hC⟩ := dbr_scalar hT ((ℓ k).integrable_comp hΦ) ((ℓ k).integrable_comp hψ)
      (hwd_scalar hd (ℓ k))
    have hPk : ∀ t ∈ Icc 0 T, ℓ k (∫ s in (0:ℝ)..t, ψ s) = ∫ s in (0:ℝ)..t, ℓ k (ψ s) := by
      intro t ht
      refine ((ℓ k).intervalIntegral_comp_comm ?_).symm
      exact (hψI.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have hRk : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ℓ k (R t) = C := by
      filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with t h1 h2
      simp only [hR, map_sub]
      rw [hPk t (Ioo_subset_Icc_self h2), h1]; ring
    have hck : ℓ k c = C := by
      simp only [hc, map_smul, smul_eq_mul]
      rw [← (ℓ k).integral_comp_comm hRi, integral_congr_ae hRk]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        Real.volume_real_Ioo, sub_zero, smul_eq_mul]
      rw [max_eq_left hT.le]
      field_simp
    filter_upwards [hRk] with t ht
    rw [ht, hck]
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ k, ℓ k (R t) = ℓ k c := ae_all_iff.2 hk
  filter_upwards [hall] with t ht
  have : R t - c = 0 := hsep _ fun k => by rw [map_sub, ht k, sub_self]
  rw [sub_eq_zero] at this
  simp only [hR] at this
  rw [← this]; abel

end vdbr

lemma sep_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ ℓ : ℕ → StrongDual ℝ H, ∀ x, (∀ k, ℓ k x = 0) → x = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  refine ⟨fun k => innerSL ℝ (d k), fun x hx => ?_⟩
  have h1 : ∀ y, inner ℝ y x = 0 := by
    intro y
    refine hd.induction_on (p := fun y => inner ℝ y x = 0) y ?_ (fun k => by simpa using hx k)
    exact isClosed_eq ((innerSL ℝ x).continuous.congr fun y => real_inner_comm _ _) continuous_const
  exact inner_self_eq_zero.1 (h1 x)

lemma sep_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] :
    ∃ ℓ : ℕ → StrongDual ℝ (StrongDual ℝ V), ∀ x, (∀ k, ℓ k x = 0) → x = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  refine ⟨fun k => ContinuousLinearMap.apply ℝ ℝ (d k), fun φ hφ => ?_⟩
  ext v
  refine hd.induction_on (p := fun v => φ v = (0 : StrongDual ℝ V) v) v ?_ (fun k => by simpa using hφ k)
  exact isClosed_eq φ.continuous continuous_const

lemma glue {Y : Type*} [TopologicalSpace Y] [T2Space Y] {T : ℝ} (hT : 0 < T) {f g : ℝ → Y}
    (hf : ContinuousOn f (Icc 0 (2 * T / 3)))
    (hg : ContinuousOn g (Icc (T / 3) T))
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo (T / 3) (2 * T / 3))), f t = g t) :
    ∃ w : ℝ → Y, ContinuousOn w (Icc 0 T) ∧ EqOn w f (Icc 0 (2 * T / 3)) ∧
      EqOn w g (Icc (T / 3) T) := by
  have s1 : Icc (T / 3) (2 * T / 3) ⊆ Icc 0 (2 * T / 3) := Icc_subset_Icc (by positivity) le_rfl
  have s2 : Icc (T / 3) (2 * T / 3) ⊆ Icc (T / 3) T := Icc_subset_Icc le_rfl (by linarith)
  have hEo : EqOn f g (Ioo (T / 3) (2 * T / 3)) :=
    Measure.eqOn_open_of_ae_eq hfg isOpen_Ioo (hf.mono (Ioo_subset_Icc_self.trans s1))
      (hg.mono (Ioo_subset_Icc_self.trans s2))
  have hE : EqOn f g (Icc (T / 3) (2 * T / 3)) :=
    hEo.of_subset_closure (hf.mono s1) (hg.mono s2) Ioo_subset_Icc_self
      (by rw [closure_Ioo (by linarith : T / 3 ≠ 2 * T / 3)])
  have hw1 : EqOn (fun t => if t < T / 2 then f t else g t) f (Icc 0 (2 * T / 3)) := by
    intro t ht
    by_cases h : t < T / 2
    · simp [h]
    · simp only [h, if_false]
      exact (hE ⟨by linarith [not_lt.1 h], ht.2⟩).symm
  have hw2 : EqOn (fun t => if t < T / 2 then f t else g t) g (Icc (T / 3) T) := by
    intro t ht
    by_cases h : t < T / 2
    · simp only [h, if_true]
      exact hE ⟨ht.1, by linarith⟩
    · simp [h]
  refine ⟨fun t => if t < T / 2 then f t else g t, ?_, hw1, hw2⟩
  intro t ht
  by_cases h : t < 2 * T / 3
  · have hc : ContinuousWithinAt (fun t => if t < T / 2 then f t else g t)
        (Icc 0 (2 * T / 3)) t :=
      (hf t ⟨ht.1, h.le⟩).congr (fun x hx => hw1 hx) (hw1 ⟨ht.1, h.le⟩)
    exact hc.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (2 * T / 3), isOpen_Iio, h, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩)
  · have h' : T / 3 < t := by linarith [not_lt.1 h]
    have hc : ContinuousWithinAt (fun t => if t < T / 2 then f t else g t)
        (Icc (T / 3) T) t :=
      (hg t ⟨h'.le, ht.2⟩).congr (fun x hx => hw2 hx) (hw2 ⟨h'.le, ht.2⟩)
    exact hc.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi (T / 3), isOpen_Ioi, h', fun x hx => ⟨hx.1.le, hx.2.2⟩⟩)

lemma ext_reg {X : Type*} [NormedAddCommGroup X] {T : ℝ} {f : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ F : ℝ → X, MemLp F 2 volume ∧ StronglyMeasurable F ∧ Integrable F volume ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), F t = f t := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  set g := hf.1.mk f
  have hg : MemLp g 2 (volume.restrict (Ioo 0 T)) := hf.ae_eq hf.1.ae_eq_mk
  refine ⟨(Ioo 0 T).indicator g, ?_, hf.1.stronglyMeasurable_mk.indicator measurableSet_Ioo, ?_, ?_⟩
  · exact (memLp_indicator_iff_restrict measurableSet_Ioo).2 hg
  · exact (integrable_indicator_iff measurableSet_Ioo).2 (hg.integrable (by norm_num))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf.1.ae_eq_mk] with t h1 h2
    rw [indicator_of_mem h1, h2]

lemma window_adm1 {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∀ t ∈ Icc 0 (2 * T / 3), uIcc t (t + T / (3 * ((n:ℝ) + 1))) ⊆ Icc 0 T := by
  intro t ht
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have h1 : 0 < T / (3 * ((n:ℝ) + 1)) := by positivity
  have h2 : T / (3 * ((n:ℝ) + 1)) ≤ T / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [uIcc_of_le (by linarith)]
  exact Icc_subset_Icc ht.1 (by linarith [ht.2])

lemma window_adm2 {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∀ t ∈ Icc (T / 3) T, uIcc t (t + -(T / (3 * ((n:ℝ) + 1)))) ⊆ Icc 0 T := by
  intro t ht
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have h1 : 0 < T / (3 * ((n:ℝ) + 1)) := by positivity
  have h2 : T / (3 * ((n:ℝ) + 1)) ≤ T / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [uIcc_of_ge (by linarith)]
  exact Icc_subset_Icc (by linarith [ht.1]) ht.2

lemma tendsto_hs {T : ℝ} : Tendsto (fun n : ℕ => T / (3 * ((n:ℝ) + 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (3 * ((n:ℝ) + 1))) atTop atTop := by
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact Filter.Tendsto.div_atTop tendsto_const_nhds h

section final
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

set_option maxHeartbeats 1000000 in
theorem ec_main (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V) (F : ℝ → H)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hut : MemLp u_t 2 (volume.restrict (Ioo 0 T)))
    (hutt : MemLp u_tt 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hd1 : HasWeakTimeDeriv T (fun t => ι (u t)) u_t)
    (hd2 : HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
      u_tt t v + A t (u t) v = inner ℝ (F t) (ι v)) :
    ∃ (ub : ℝ → V) (vb : ℝ → H), ContinuousOn ub (Icc 0 T) ∧ ContinuousOn vb (Icc 0 T) ∧
      ub =ᵐ[volume.restrict (Ioo 0 T)] u ∧ vb =ᵐ[volume.restrict (Ioo 0 T)] u_t ∧
      IntegrableOn (fun t => 2 * inner ℝ (F t) (u_t t) + A' t (u t) (u t)) (Ioo 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + A t (ub t) (ub t) =
        ‖vb 0‖ ^ 2 + A 0 (ub 0) (ub 0) +
          ∫ s in (0 : ℝ)..t, (2 * inner ℝ (F s) (u_t s) + A' s (u s) (u s)) := by
  have hFH : FormHyp T M A A' := ⟨hAM, hA'M, hsymm, hmeas, hftc⟩
  obtain ⟨U, hU2, hUm, hUi, hUae⟩ := ext_reg hu
  obtain ⟨Vt, hV2, hVm, hVi, hVae⟩ := ext_reg hut
  obtain ⟨Fx, hF2, hFm, hFi, hFae⟩ := ext_reg hF
  obtain ⟨Z, hZ2, hZm, hZi, hZae⟩ := ext_reg hutt
  have hd1' : HasWeakTimeDeriv T (fun t => ι (U t)) Vt := by
    refine hwd_congr hd1 ?_ (hVae.mono fun t h => h.symm)
    filter_upwards [hUae] with t h; rw [h]
  have hd2' : HasWeakTimeDeriv T (fun t => jE ι (Vt t)) Z := by
    refine hwd_congr hd2 ?_ (hZae.mono fun t h => h.symm)
    filter_upwards [hVae] with t h; rw [h]; rfl
  -- continuous representatives
  obtain ⟨ℓH, hℓH⟩ := sep_hilbert (H := H)
  obtain ⟨ℓV, hℓV⟩ := sep_dual (V := V)
  obtain ⟨c1, hc1⟩ := vec_dbr ℓH hℓH hT hd1' (ι.integrable_comp hUi).integrableOn hVi.integrableOn
  obtain ⟨c2, hc2⟩ := vec_dbr ℓV hℓV hT hd2' ((jE ι).integrable_comp hVi).integrableOn
    hZi.integrableOn
  set Ub : ℝ → H := fun t => c1 + ∫ s in (0:ℝ)..t, Vt s with hUbdef
  set Wb : ℝ → StrongDual ℝ V := fun t => c2 + ∫ s in (0:ℝ)..t, Z s with hWbdef
  have hS : SolHyp ι T A U Vt Z Fx Ub Wb := by
    refine ⟨hU2, hUm, hUi, hV2, hVm, hVi, hF2, hFm, hFi, hZi, ?_, ?_, ?_, ?_, ?_⟩
    · intro s _ t _
      simp only [hUbdef]
      rw [add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left hVi.intervalIntegrable hVi.intervalIntegrable]
    · exact hc1
    · intro s _ t _
      simp only [hWbdef]
      rw [add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left hZi.intervalIntegrable hZi.intervalIntegrable]
    · exact hc2
    · filter_upwards [heq, hUae, hFae, hZae] with r h1 h2 h3 h4
      ext v
      simp only [ContinuousLinearMap.sub_apply, jE_apply]
      rw [h2, h3, h4]
      linarith [h1 v]
  -- the two windows
  have hT3 : (0:ℝ) < 2 * T / 3 := by positivity
  have hw1 : Icc 0 (2 * T / 3) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
  have hw2 : Icc (T / 3) T ⊆ Icc 0 T := Icc_subset_Icc (by positivity) le_rfl
  set hs1 : ℕ → ℝ := fun n => T / (3 * ((n:ℝ) + 1)) with hhs1
  set hs2 : ℕ → ℝ := fun n => -(T / (3 * ((n:ℝ) + 1))) with hhs2
  have hs10 : ∀ n, hs1 n ≠ 0 := fun n => by positivity
  have hs20 : ∀ n, hs2 n ≠ 0 := fun n => by simp only [hhs2, neg_ne_zero]; positivity
  have hl1 : Tendsto hs1 atTop (𝓝 0) := tendsto_hs
  have hl2 : Tendsto hs2 atTop (𝓝 0) := by simpa using (tendsto_hs (T := T)).neg
  obtain ⟨ub1, vb1, tU1, tV1, cU1, cV1, aU1, aV1⟩ := window_limit hFH hθ hcoer hS hT3 hw1 hs1
    hs10 hl1 (fun n => window_adm1 hT n)
  obtain ⟨ub2, vb2, tU2, tV2, cU2, cV2, aU2, aV2⟩ := window_limit hFH hθ hcoer hS
    (by linarith : T / 3 < T) hw2 hs2 hs20 hl2 (fun n => window_adm2 hT n)
  have en1 := window_energy hFH hS hT3 hw1 hs1 hs10 hl1 (fun n => window_adm1 hT n)
    (fun t ht => tU1.tendsto_at ht) (fun t ht => tV1.tendsto_at ht)
  have en2 := window_energy hFH hS (by linarith : T / 3 < T) hw2 hs2 hs20 hl2
    (fun n => window_adm2 hT n) (fun t ht => tU2.tendsto_at ht) (fun t ht => tV2.tendsto_at ht)
  -- gluing
  have hov : ∀ {f1 f2 : ℝ → V}, (∀ᵐ t, t ∈ Icc 0 (2 * T / 3) → f1 t = U t) →
      (∀ᵐ t, t ∈ Icc (T / 3) T → f2 t = U t) →
      ∀ᵐ t ∂(volume.restrict (Ioo (T / 3) (2 * T / 3))), f1 t = f2 t := by
    intro f1 f2 h1 h2
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1, h2] with t a1 a2 ht
    rw [a1 ⟨by linarith [ht.1], ht.2.le⟩, a2 ⟨ht.1.le, by linarith [ht.2]⟩]
  have hovV : ∀ᵐ t ∂(volume.restrict (Ioo (T / 3) (2 * T / 3))), vb1 t = vb2 t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [aV1, aV2] with t a1 a2 ht
    rw [a1 ⟨by linarith [ht.1], ht.2.le⟩, a2 ⟨ht.1.le, by linarith [ht.2]⟩]
  obtain ⟨ub, cub, eub1, eub2⟩ := glue hT cU1 cU2 (hov aU1 aU2)
  obtain ⟨vb, cvb, evb1, evb2⟩ := glue hT cV1 cV2 hovV
  have hubU : ∀ᵐ t, t ∈ Icc 0 T → ub t = U t := by
    filter_upwards [aU1, aU2] with t a1 a2 ht
    by_cases h : t ≤ 2 * T / 3
    · rw [eub1 ⟨ht.1, h⟩, a1 ⟨ht.1, h⟩]
    · have h' : T / 3 ≤ t := by linarith [not_le.1 h]
      rw [eub2 ⟨h', ht.2⟩, a2 ⟨h', ht.2⟩]
  have hvbV : ∀ᵐ t, t ∈ Icc 0 T → vb t = Vt t := by
    filter_upwards [aV1, aV2] with t a1 a2 ht
    by_cases h : t ≤ 2 * T / 3
    · rw [evb1 ⟨ht.1, h⟩, a1 ⟨ht.1, h⟩]
    · have h' : T / 3 ≤ t := by linarith [not_le.1 h]
      rw [evb2 ⟨h', ht.2⟩, a2 ⟨h', ht.2⟩]
  have hubu : ub =ᵐ[volume.restrict (Ioo 0 T)] u := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hUae' : ∀ᵐ t, t ∈ Ioo 0 T → U t = u t := (ae_restrict_iff' measurableSet_Ioo).1 hUae
    filter_upwards [hubU, hUae'] with t a1 a2 ht
    rw [a1 (Ioo_subset_Icc_self ht), a2 ht]
  have hvbu : vb =ᵐ[volume.restrict (Ioo 0 T)] u_t := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hVae' : ∀ᵐ t, t ∈ Ioo 0 T → Vt t = u_t t := (ae_restrict_iff' measurableSet_Ioo).1 hVae
    filter_upwards [hvbV, hVae'] with t a1 a2 ht
    rw [a1 (Ioo_subset_Icc_self ht), a2 ht]
  -- the integrand
  set gU : ℝ → ℝ := fun r => 2 * inner ℝ (Fx r) (Vt r) + A' r (U r) (U r) with hgU
  set gu : ℝ → ℝ := fun r => 2 * inner ℝ (F r) (u_t r) + A' r (u r) (u r) with hgu
  have hgae : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), gU r = gu r := by
    filter_upwards [hUae, hVae, hFae] with r h1 h2 h3
    simp only [hgU, hgu, h1, h2, h3]
  have hgUint : IntegrableOn gU (Ioo 0 T) := by
    have i1 : Integrable (fun r => inner ℝ (Fx r) (Vt r)) volume := by
      have := l2_prod_int hF2 hV2
      refine this.mono' (hFm.aestronglyMeasurable.inner hVm.aestronglyMeasurable)
        (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    have i2 : IntegrableOn (fun r => A' r (U r) (U r)) (Ioo 0 T) := by
      have hm := aesm_cara A' hmeas (μ := volume.restrict (Ioo 0 T))
        hUm.aestronglyMeasurable hUm.aestronglyMeasurable
      refine (hU2.norm.integrable_sq.const_mul |M|).integrableOn.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs]
      refine (hA'M r (Ioo_subset_Icc_self hr) _ _).trans ?_
      have := le_abs_self M
      calc M * ‖U r‖ * ‖U r‖ ≤ |M| * ‖U r‖ * ‖U r‖ := by gcongr
        _ = |M| * ‖U r‖ ^ 2 := by ring
    exact (i1.const_mul 2).integrableOn.add i2
  have hguint : IntegrableOn gu (Ioo 0 T) := hgUint.congr_fun_ae hgae
  have hgUI : IntegrableOn gU (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hgUint)
  have hint_eq : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫ r in s..t, gU r = ∫ r in s..t, gu r := by
    intro s hs t ht
    refine intervalIntegral.integral_congr_ae ?_
    exact ae_ioc_of_ioo hgae (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))
  refine ⟨ub, vb, cub, cvb, hubu, hvbu, hguint, fun t ht => ?_⟩
  have h0 : (0:ℝ) ∈ Icc 0 (2 * T / 3) := ⟨le_rfl, hT3.le⟩
  rw [← hint_eq 0 ⟨le_rfl, hT.le⟩ t ht]
  by_cases h : t ≤ 2 * T / 3
  · have := en1 0 h0 t ⟨ht.1, h⟩
    rw [eub1 ⟨ht.1, h⟩, evb1 ⟨ht.1, h⟩, eub1 h0, evb1 h0]
    exact this
  · have h' : T / 3 ≤ t := by linarith [not_le.1 h]
    have hT3' : T / 3 ∈ Icc (T / 3) T := ⟨le_rfl, by linarith⟩
    have hT3'' : T / 3 ∈ Icc 0 (2 * T / 3) := ⟨by positivity, by linarith⟩
    have e2 := en2 (T / 3) hT3' t ⟨h', ht.2⟩
    have e1 := en1 0 h0 (T / 3) hT3''
    rw [eub2 ⟨h', ht.2⟩, evb2 ⟨h', ht.2⟩, eub1 h0, evb1 h0, e2]
    rw [← eub2 hT3', ← evb2 hT3', eub1 hT3'', evb1 hT3'', e1]
    have i1 : IntervalIntegrable gU volume 0 (T / 3) :=
      (hgUI.mono_set (by rw [uIcc_of_le (by positivity)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
    have i2 : IntervalIntegrable gU volume (T / 3) t :=
      (hgUI.mono_set (by rw [uIcc_of_le h']; exact Icc_subset_Icc (by positivity) ht.2)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    ring

end final

end HypW


open HunterPDE.Hyperbolic MeasureTheory Set in
theorem solution {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V) (F : ℝ → H)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hut : MemLp u_t 2 (volume.restrict (Ioo 0 T)))
    (hutt : MemLp u_tt 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hd1 : HasWeakTimeDeriv T (fun t => ι (u t)) u_t)
    (hd2 : HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
      u_tt t v + A t (u t) v = inner ℝ (F t) (ι v)) :
    ∃ (ub : ℝ → V) (vb : ℝ → H), ContinuousOn ub (Icc 0 T) ∧ ContinuousOn vb (Icc 0 T) ∧
      ub =ᵐ[volume.restrict (Ioo 0 T)] u ∧ vb =ᵐ[volume.restrict (Ioo 0 T)] u_t ∧
      IntegrableOn (fun t => 2 * inner ℝ (F t) (u_t t) + A' t (u t) (u t)) (Ioo 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + A t (ub t) (ub t) =
        ‖vb 0‖ ^ 2 + A 0 (ub 0) (ub 0) +
          ∫ s in (0 : ℝ)..t, (2 * inner ℝ (F s) (u_t s) + A' s (u s) (u s)) :=
  HypW.ec_main ι hι hdense T hT A A' M θ lam hθ hAM hA'M hsymm hcoer hmeas hftc u u_t u_tt F
    hu hut hutt hF hd1 hd2 heq
