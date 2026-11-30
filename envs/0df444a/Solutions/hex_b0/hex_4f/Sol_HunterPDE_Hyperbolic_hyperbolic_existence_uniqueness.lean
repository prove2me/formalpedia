-- Prove2me | solution 1 for HunterPDE.Hyperbolic.hyperbolic_existence_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:00:44.86707+00:00
-- url     : https://prove2.me/submissions/149355cb-2f98-4675-a608-e1c0a5451626

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv
import Definitions.hex_a8.hex_2e.Def_HunterPDE_Hyperbolic_H10
import Definitions.hex_9b.hex_46.Def_HunterPDE_Hyperbolic_WaveOperator
import Theorems.hex_b9.hex_aa.Thm_HunterPDE_Parabolic_h10_l2_dense_embeddings
import Theorems.hex_23.hex_57.Thm_HunterPDE_Hyperbolic_form_lipschitz_representative
import Theorems.hex_74.hex_c5.Thm_HunterPDE_Hyperbolic_abstract_energy_continuity
import Theorems.hex_33.hex_cf.Thm_HunterPDE_Hyperbolic_abstract_galerkin_weak_solution
import Theorems.hex_4a.hex_31.Thm_HunterPDE_Hyperbolic_weak_solution_unique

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

-- ===== Bound =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

/-- `(∫₀ᵗ g)² ≤ t ∫₀ᵗ g²`. -/
lemma sq_intervalIntegral_le {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume 0 t) :
    (∫ s in (0:ℝ)..t, g s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, g s ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  set m := (∫ s in (0:ℝ)..t, g s) / t
  have h0 : 0 ≤ ∫ s in (0:ℝ)..t, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg _)
  have e : ∫ s in (0:ℝ)..t, (g s - m) ^ 2 =
      (∫ s in (0:ℝ)..t, g s ^ 2) - 2 * m * (∫ s in (0:ℝ)..t, g s) + t * m ^ 2 := by
    have : ∀ s, (g s - m) ^ 2 = g s ^ 2 - 2 * m * g s + m ^ 2 := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  rw [e] at h0
  have hm : m * t = ∫ s in (0:ℝ)..t, g s := by simp only [m]; field_simp
  rw [← hm] at h0 ⊢
  nlinarith [h0]

lemma ae_Icc_of_ae_Ioo {T t : ℝ} (htT : t ≤ T) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), p s := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), p s :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) h
  rwa [← ae_restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]

lemma intervalIntegrable_of_Ioo {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T)) : IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have : IntegrableOn g (Ioc 0 T) := (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hg
  exact this.mono_set (Ioc_subset_Ioc_right ht.2)

lemma intervalIntegrable_of_contOn {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t :=
  (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable

section bound
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem energy_bound (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {M θ lam : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (ub u : ℝ → V) (vb u_t f : ℝ → H)
    (hubc : ContinuousOn ub (Icc 0 T)) (hvbc : ContinuousOn vb (Icc 0 T))
    (hub : ub =ᵐ[volume.restrict (Ioo 0 T)] u) (hvb : vb =ᵐ[volume.restrict (Ioo 0 T)] u_t)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hint : IntegrableOn (fun s => 2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) (Ioo 0 T))
    (hftc : ∀ t ∈ Icc 0 T, ι (ub t) = ι (ub 0) + ∫ s in (0:ℝ)..t, vb s)
    (hE : ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + A t (ub t) (ub t) = ‖vb 0‖ ^ 2 + A 0 (ub 0) (ub 0) +
        ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s))) :
    ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤
      (‖vb 0‖ ^ 2 + (M + 2 * |lam| * ‖ι‖ ^ 2) * ‖ub 0‖ ^ 2 + ∫ s in Ioo 0 T, ‖f s‖ ^ 2) *
        Real.exp ((1 + 2 * |lam| * T + M / θ) * t) := by
  set N : ℝ → ℝ := fun t => ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 with hN
  have hNc : ContinuousOn N (Icc 0 T) :=
    ((continuous_norm.comp_continuousOn hvbc).pow 2).add
      (continuousOn_const.mul ((continuous_norm.comp_continuousOn hubc).pow 2))
  have hc0 : 0 ≤ 1 + 2 * |lam| * T + M / θ := by
    have := div_nonneg hM hθ.le; have := abs_nonneg lam; nlinarith
  refine gronwall_int hc0 hNc ?_
  intro t ht
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfi : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ioo 0 T) := hf.norm.integrable_sq
  have hNi := intervalIntegrable_of_contOn ht hNc
  have hvbi : IntervalIntegrable (fun s => ‖vb s‖ ^ 2) volume 0 t :=
    intervalIntegrable_of_contOn ht ((continuous_norm.comp_continuousOn hvbc).pow 2)
  have hvbi1 : IntervalIntegrable (fun s => ‖vb s‖) volume 0 t :=
    intervalIntegrable_of_contOn ht (continuous_norm.comp_continuousOn hvbc)
  have hubi : IntervalIntegrable (fun s => ‖ub s‖ ^ 2) volume 0 t :=
    intervalIntegrable_of_contOn ht ((continuous_norm.comp_continuousOn hubc).pow 2)
  -- (1) the integral term
  have hI : ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) ≤
      (∫ s in Ioo 0 T, ‖f s‖ ^ 2) + (1 + M / θ) * ∫ s in (0:ℝ)..t, N s := by
    have h1 : ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) ≤
        ∫ s in (0:ℝ)..t, (‖f s‖ ^ 2 + (1 + M / θ) * N s) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 (intervalIntegrable_of_Ioo ht hint)
        ((intervalIntegrable_of_Ioo ht hfi).add (hNi.const_mul _)) ?_
      have hm : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), s ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
      filter_upwards [ae_Icc_of_ae_Ioo ht.2 hub, ae_Icc_of_ae_Ioo ht.2 hvb, hm] with s h1 h2 h3
      have hsT : s ∈ Icc 0 T := ⟨h3.1, h3.2.trans ht.2⟩
      have ha := hA'M s hsT (u s) (u s)
      have hin : inner ℝ (f s) (u_t s) ≤ ‖f s‖ * ‖u_t s‖ := real_inner_le_norm _ _
      rw [← h1] at ha ⊢; rw [← h2] at hin ⊢
      have hN' : N s = ‖vb s‖ ^ 2 + θ * ‖ub s‖ ^ 2 := rfl
      rw [hN']
      have e1 : M * ‖ub s‖ ^ 2 = (M / θ) * (θ * ‖ub s‖ ^ 2) := by field_simp
      have hMθ : 0 ≤ M / θ := div_nonneg hM hθ.le
      have : A' s (ub s) (ub s) ≤ M * ‖ub s‖ ^ 2 := by
        have := (abs_le.1 ha).2; nlinarith
      nlinarith [sq_nonneg (‖f s‖ - ‖vb s‖), sq_nonneg ‖vb s‖, mul_nonneg hMθ (sq_nonneg ‖vb s‖),
        mul_nonneg hθ.le (sq_nonneg ‖ub s‖)]
    have h2 : ∫ s in (0:ℝ)..t, (‖f s‖ ^ 2 + (1 + M / θ) * N s) =
        (∫ s in (0:ℝ)..t, ‖f s‖ ^ 2) + (1 + M / θ) * ∫ s in (0:ℝ)..t, N s := by
      rw [intervalIntegral.integral_add (intervalIntegrable_of_Ioo ht hfi) (hNi.const_mul _),
        intervalIntegral.integral_const_mul]
    have h3 : ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2 ≤ ∫ s in Ioo 0 T, ‖f s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Ioc_eq_integral_Ioo' (by simp) ]
      · refine setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hfi)
          (Eventually.of_forall fun s => sq_nonneg _) ?_
        exact (Ioc_subset_Ioc_right ht.2).eventuallyLE
    linarith
  -- (2) the lower-order term
  have hιub : ‖ι (ub t)‖ ^ 2 ≤ 2 * ‖ι‖ ^ 2 * ‖ub 0‖ ^ 2 + 2 * T * ∫ s in (0:ℝ)..t, N s := by
    have e := hftc t ht
    have h1 : ‖ι (ub t)‖ ≤ ‖ι‖ * ‖ub 0‖ + ∫ s in (0:ℝ)..t, ‖vb s‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (ι.le_opNorm _) ?_)
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 := sq_intervalIntegral_le ht.1 hvbi1 hvbi
    have h3 : ∫ s in (0:ℝ)..t, ‖vb s‖ ^ 2 ≤ ∫ s in (0:ℝ)..t, N s := by
      refine intervalIntegral.integral_mono_on ht.1 hvbi hNi fun s _ => ?_
      have := mul_nonneg hθ.le (sq_nonneg ‖ub s‖); simp only [hN]; linarith
    have h4 : 0 ≤ ∫ s in (0:ℝ)..t, ‖vb s‖ :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => norm_nonneg _
    have h5 : 0 ≤ ∫ s in (0:ℝ)..t, ‖vb s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg _
    have h6 : 0 ≤ ‖ι‖ * ‖ub 0‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h7 : ‖ι (ub t)‖ ^ 2 ≤ (‖ι‖ * ‖ub 0‖ + ∫ s in (0:ℝ)..t, ‖vb s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖ι‖ * ‖ub 0‖ - ∫ s in (0:ℝ)..t, ‖vb s‖), ht.2, ht.1]
  -- (3) assemble
  have hco := hcoer t ht (ub t)
  have hE' := hE t ht
  have hA0 : A 0 (ub 0) (ub 0) ≤ M * ‖ub 0‖ ^ 2 := by
    have := (abs_le.1 (hAM 0 hT0 (ub 0) (ub 0))).2; nlinarith
  have hlam : lam * ‖ι (ub t)‖ ^ 2 ≤ |lam| * ‖ι (ub t)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hlam2 : |lam| * ‖ι (ub t)‖ ^ 2 ≤
      |lam| * (2 * ‖ι‖ ^ 2 * ‖ub 0‖ ^ 2 + 2 * T * ∫ s in (0:ℝ)..t, N s) :=
    mul_le_mul_of_nonneg_left hιub (abs_nonneg _)
  show ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤ _
  nlinarith

end bound

section est
variable {V H D : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H] [NormedAddCommGroup D]

lemma sup_eLpNorm_bounds {T : ℝ} (hT : 0 < T) (ub : ℝ → V) (vb : ℝ → H) (z : ℝ → D) (f : ℝ → H)
    {B θ K M : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤ B)
    (hz : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖z t‖ ≤ K * ‖f t‖ + M * ‖ub t‖)
    (hzm : AEStronglyMeasurable z (volume.restrict (Ioo 0 T)))
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    eLpNorm ub ⊤ (volume.restrict (Ioo 0 T)) + eLpNorm vb ⊤ (volume.restrict (Ioo 0 T)) +
        eLpNorm z 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (Real.sqrt B / Real.sqrt θ + Real.sqrt B +
          Real.sqrt T * (M * (Real.sqrt B / Real.sqrt θ))) +
        ENNReal.ofReal K * eLpNorm f 2 (volume.restrict (Ioo 0 T)) := by
  set μ := volume.restrict (Ioo (0:ℝ) T)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hub : ∀ t ∈ Icc 0 T, ‖ub t‖ ≤ Real.sqrt B / Real.sqrt θ := by
    intro t ht
    have h1 := hbound t ht
    rw [le_div_iff₀ hsθ, ← Real.sqrt_sq (norm_nonneg (ub t)), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖vb t‖])
  have hvb : ∀ t ∈ Icc 0 T, ‖vb t‖ ≤ Real.sqrt B := by
    intro t ht
    have h1 := hbound t ht
    rw [← Real.sqrt_sq (norm_nonneg (vb t))]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hθ.le (sq_nonneg ‖ub t‖)])
  have e1 : eLpNorm ub ⊤ μ ≤ ENNReal.ofReal (Real.sqrt B / Real.sqrt θ) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (hmem.mono fun t ht => hub t (Ioo_subset_Icc_self ht))
  have e2 : eLpNorm vb ⊤ μ ≤ ENNReal.ofReal (Real.sqrt B) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (hmem.mono fun t ht => hvb t (Ioo_subset_Icc_self ht))
  set c1 := M * (Real.sqrt B / Real.sqrt θ)
  have e3 : eLpNorm z 2 μ ≤ eLpNorm (fun t => K * ‖f t‖ + c1) 2 μ := by
    refine eLpNorm_mono_ae_real ?_
    filter_upwards [hz, hmem] with t h1 h2
    exact h1.trans (by gcongr; exact mul_le_mul_of_nonneg_left (hub t (Ioo_subset_Icc_self h2)) hM)
  have e4 : eLpNorm (fun t => K * ‖f t‖ + c1) 2 μ ≤
      eLpNorm (fun t => K * ‖f t‖) 2 μ + eLpNorm (fun _ => c1) 2 μ :=
    eLpNorm_add_le (hf.aestronglyMeasurable.norm.const_mul K) aestronglyMeasurable_const
      (by norm_num)
  have e5 : eLpNorm (fun t => K * ‖f t‖) 2 μ = ENNReal.ofReal K * eLpNorm f 2 μ := by
    have : (fun t => K * ‖f t‖) = K • (fun t => ‖f t‖) := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hK]
  have e6 : eLpNorm (fun _ : ℝ => c1) 2 μ ≤ ENNReal.ofReal (Real.sqrt T * c1) := by
    have hc1 : 0 ≤ c1 := by positivity
    have := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (f := fun _ : ℝ => c1) (C := c1)
      (Eventually.of_forall fun t => by simp [abs_of_nonneg hc1])
    refine this.trans (le_of_eq ?_)
    have hμ : μ univ = ENNReal.ofReal T := by
      simp [μ, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
    rw [hμ, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, one_div]
  calc eLpNorm ub ⊤ μ + eLpNorm vb ⊤ μ + eLpNorm z 2 μ
      ≤ ENNReal.ofReal (Real.sqrt B / Real.sqrt θ) + ENNReal.ofReal (Real.sqrt B) +
          (ENNReal.ofReal K * eLpNorm f 2 μ + ENNReal.ofReal (Real.sqrt T * c1)) := by
        gcongr
        exact e3.trans (e4.trans (by rw [e5]; gcongr))
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring

end est

end HypW

-- ===== H10Inst =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypMain
open HunterPDE.Hyperbolic HypW

section abs
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The embedding `ℋ → 𝒱'`, `h ↦ (v ↦ (h, ι v))`, as a continuous linear map. -/
noncomputable def jL (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ)

lemma jL_apply (ι : V →L[ℝ] H) (h : H) : jL ι h = (innerSL ℝ h).comp ι := rfl

lemma jL_injective (ι : V →L[ℝ] H) (hd : DenseRange ι) : Function.Injective (jL ι) := by
  intro a b hab
  rw [← sub_eq_zero]
  have h1 : ∀ v, inner ℝ (a - b) (ι v) = 0 := by
    intro v
    have := congrArg (fun L => L v) hab
    simp only [jL_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at this
    rw [inner_sub_left, this, sub_self]
  have h2 : ∀ x, inner ℝ (a - b) x = 0 := by
    intro x
    refine hd.induction_on x ?_ h1
    exact isClosed_eq ((innerSL ℝ (a - b)).continuous) continuous_const
  exact inner_self_eq_zero.1 (h2 _)

end abs

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

noncomputable instance (priority := high) fEMS : MeasureSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
noncomputable instance (priority := high) fH10NACG : NormedAddCommGroup (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10SACG : SeminormedAddCommGroup (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10IPS : InnerProductSpace ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10NS : NormedSpace ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10Mod : Module ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1NACG : NormedAddCommGroup (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1SACG : SeminormedAddCommGroup (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1NS : NormedSpace ℝ (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1Mod : Module ℝ (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1CS : CompleteSpace (Hm1 n Ω) := inferInstance

instance instCS : CompleteSpace (H10 n Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

instance instSepJet : TopologicalSpace.SeparableSpace (Jet n) := by
  have : ProperSpace (Jet n) := FiniteDimensional.proper ℝ _
  infer_instance

instance instSep : TopologicalSpace.SeparableSpace (H10 n Ω) := by
  have : SecondCountableTopology (JetL2 n Ω) := inferInstance
  infer_instance

lemma toL2_injective (hΩ : IsOpen Ω) : Function.Injective (toL2 n Ω) :=
  (HunterPDE.Parabolic.h10_l2_dense_embeddings hΩ).1

lemma toL2_dense (hΩ : IsOpen Ω) : DenseRange (toL2 n Ω) :=
  (HunterPDE.Parabolic.h10_l2_dense_embeddings hΩ).2.1


/-- Pointwise-in-`v` a.e. identities upgrade to a.e. identities of functionals (separable `V`). -/
lemma ae_eq_dual_of_forall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] {μ : Measure ℝ} {L₁ L₂ : ℝ → StrongDual ℝ V}
    (h : ∀ v, ∀ᵐ t ∂μ, L₁ t v = L₂ t v) : ∀ᵐ t ∂μ, L₁ t = L₂ t := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have hall : ∀ᵐ t ∂μ, ∀ v ∈ D, L₁ t v = L₂ t v := (ae_ball_iff hDc).2 fun v _ => h v
  filter_upwards [hall] with t ht
  ext v
  have hcl : IsClosed {v : V | L₁ t v = L₂ t v} := isClosed_eq (L₁ t).continuous (L₂ t).continuous
  have : closure D ⊆ {v : V | L₁ t v = L₂ t v} := closure_minimal (fun v hv => ht v hv) hcl
  exact this (hDd.closure_eq ▸ mem_univ v)

end HypMain

-- ===== Main =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypMain
open HunterPDE.Hyperbolic HypW

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

lemma l2ToHm1_eq (f : L2 n Ω) : l2ToHm1 f = jL (toL2 n Ω) f := rfl

set_option maxHeartbeats 2000000 in
theorem main_thm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (P : Coeffs n) (hA : Assumption71 Ω T P) :
    ∃ C : ℝ≥0, ∀ (f : ℝ → L2 n Ω), MemLp f 2 (volume.restrict (Ioo 0 T)) →
      ∀ (g : H10 n Ω) (h : L2 n Ω),
        ∃ (u : ℝ → H10 n Ω) (u_t : ℝ → L2 n Ω) (u_tt : ℝ → Hm1 n Ω),
          IsWeakSolution Ω T P f g h u u_t u_tt ∧
          (∀ (u' : ℝ → H10 n Ω) (u'_t : ℝ → L2 n Ω) (u'_tt : ℝ → Hm1 n Ω),
            IsWeakSolution Ω T P f g h u' u'_t u'_tt → ∀ t ∈ Icc 0 T, u' t = u t) ∧
          eLpNorm u ⊤ (volume.restrict (Ioo 0 T)) + eLpNorm u_t ⊤ (volume.restrict (Ioo 0 T)) +
              eLpNorm u_tt 2 (volume.restrict (Ioo 0 T)) ≤
            (C : ℝ≥0∞) * (eLpNorm f 2 (volume.restrict (Ioo 0 T)) + ‖g‖ₑ + ‖h‖ₑ) := by
  have hΩo : IsOpen Ω := hA.1
  have hT : 0 < T := hA.2.2.1
  obtain ⟨A, A', M0, θ, lam, hθ, hAM0, hA'M0, hsymm, hcoer, hmeas, hftc, hAE⟩ :=
    form_lipschitz_representative Ω T P hA
  set M := |M0| with hMdef
  have hM : 0 ≤ M := abs_nonneg _
  have hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hAM0 t ht x y).trans (by gcongr; exact le_abs_self _)
  have hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hA'M0 t ht x y).trans (by gcongr; exact le_abs_self _)
  set ι := toL2 n Ω with hιdef
  have hι := toL2_injective hΩo
  have hd := toL2_dense hΩo
  set K := ‖ι‖ with hK
  set c := 1 + 2 * |lam| * T + M / θ with hc
  set Q := M + 2 * |lam| * K ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C0 := Real.sqrt (Real.exp (c * T)) * (1 + Real.sqrt Q) with hC0
  set Cr := C0 * (1 + (1 + M * Real.sqrt T) / Real.sqrt θ) + K with hCr
  have hC0nn : 0 ≤ C0 := by positivity
  have hCrnn : 0 ≤ Cr := by positivity
  refine ⟨Cr.toNNReal, fun f hf g h => ?_⟩
  obtain ⟨u, u_t, u_tt, hu, hut, hutt, hd1, hd2, heq, ⟨U, hUc, hUae, hU0⟩, ⟨W, hWc, hWae, hW0⟩⟩ :=
    abstract_galerkin_weak_solution ι hι hd T hT A A' M θ lam hθ hAM hA'M hsymm hcoer hmeas hftc
      f hf g h
  obtain ⟨ub, vb, hubc, hvbc, hub, hvb, hint, hE⟩ :=
    abstract_energy_continuity ι hι hd T hT A A' M θ lam hθ hAM hA'M hsymm hcoer hmeas hftc
      u u_t u_tt f hu hut hutt hf hd1 hd2 heq
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  -- initial values
  have hub0 : ub 0 = g := by
    have hc1 : ContinuousOn (fun t => ι (ub t)) (Icc 0 T) := ι.continuous.comp_continuousOn hubc
    have hae : (fun t => ι (ub t)) =ᵐ[volume.restrict (Ioo 0 T)] U := by
      filter_upwards [hub, hUae] with t h1 h2; rw [h1, h2]
    have := eqOn_Icc_of_ae hT hc1 hUc hae hT0
    exact hι (this.trans hU0)
  have hvb0 : vb 0 = h := by
    have hc1 : ContinuousOn (fun t => jL ι (vb t)) (Icc 0 T) :=
      (jL ι).continuous.comp_continuousOn hvbc
    have hae : (fun t => jL ι (vb t)) =ᵐ[volume.restrict (Ioo 0 T)] W := by
      filter_upwards [hvb, hWae] with t h1 h2; rw [h1, h2]; rfl
    have := eqOn_Icc_of_ae hT hc1 hWc hae hT0
    exact jL_injective ι hd (this.trans hW0)
  -- the weak solution
  have hsol : IsWeakSolution Ω T P f g h ub vb u_tt := by
    refine ⟨?_, ?_, hubc, hvbc, hutt, ?_, hub0, hvb0⟩
    · refine hwd_congr hd1 ?_ hvb.symm
      filter_upwards [hub] with t ht; rw [ht]
    · refine hwd_congr hd2 ?_ (Eventually.of_forall fun t => rfl)
      filter_upwards [hvb] with t ht; rw [ht]; rfl
    · intro v
      have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          u_tt t v + form P (ub t) v t = inner ℝ (f t) (ι v) := by
        filter_upwards [heq, hAE, hub] with t h1 h2 h3
        rw [(h2 (ub t) v).1, h3]; exact h1 v
      rwa [← ae_restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  refine ⟨ub, vb, u_tt, hsol, fun u' u't u'tt hs' t ht =>
    weak_solution_unique Ω T P hA f hf g h ub vb u_tt u' u't u'tt hsol hs' t ht, ?_⟩
  -- the estimate
  have hvbi : IntegrableOn vb (Ioo 0 T) := (hvbc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hftcub : ∀ t ∈ Icc 0 T, ι (ub t) = ι (ub 0) + ∫ s in (0:ℝ)..t, vb s := by
    intro t ht
    have := ftc_vec hT hsol.1 (ι.continuous.comp_continuousOn hubc) hvbi 0 hT0 t ht
    rw [← this]; abel
  have hbnd := energy_bound ι hT A A' hθ hM hAM hA'M hcoer ub u vb u_t f hubc hvbc hub hvb hf
    hint hftcub hE
  rw [hub0, hvb0] at hbnd
  set μ := volume.restrict (Ioo (0:ℝ) T) with hμ
  set Fn := (eLpNorm f 2 μ).toReal with hFndef
  have hFn0 : 0 ≤ Fn := ENNReal.toReal_nonneg
  have hFn : ∫ s in Ioo 0 T, ‖f s‖ ^ 2 = Fn ^ 2 := by
    have e := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hI0 : 0 ≤ ∫ a, ‖f a‖ ^ (2:ℝ≥0∞).toReal ∂μ := integral_nonneg fun a => by positivity
    rw [hFndef, e, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hI0]
    simp only [ENNReal.toReal_ofNat]
    norm_num
    rfl
  set E := ‖h‖ ^ 2 + Q * ‖g‖ ^ 2 + Fn ^ 2 with hEdef
  have hE0 : 0 ≤ E := by positivity
  set B := E * Real.exp (c * T) with hBdef
  have hc0 : 0 ≤ c := by
    have := div_nonneg hM hθ.le; have := abs_nonneg lam; nlinarith
  have hB : ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤ B := by
    intro t ht
    refine (hbnd t ht).trans ?_
    rw [hFn]
    have : Real.exp (c * t) ≤ Real.exp (c * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hc0)
    have h1 : ‖h‖ ^ 2 + (M + 2 * |lam| * ‖ι‖ ^ 2) * ‖g‖ ^ 2 + Fn ^ 2 = E := rfl
    rw [h1]
    exact mul_le_mul_of_nonneg_left this hE0
  have hz : ∀ᵐ t ∂μ, ‖u_tt t‖ ≤ K * ‖f t‖ + M * ‖ub t‖ := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
    filter_upwards [heq, hub, hmem] with t h1 h2 h3
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e1 : u_tt t v = inner ℝ (f t) (ι v) - A t (u t) v := by linarith [h1 v]
    rw [e1, Real.norm_eq_abs, ← h2]
    have i1 : |inner ℝ (f t) (ι v)| ≤ ‖f t‖ * (K * ‖v‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ι.le_opNorm v) (norm_nonneg _))
    have i2 := hAM t (Ioo_subset_Icc_self h3) (ub t) v
    calc |inner ℝ (f t) (ι v) - A t (ub t) v| ≤ |inner ℝ (f t) (ι v)| + |A t (ub t) v| :=
          abs_sub _ _
      _ ≤ ‖f t‖ * (K * ‖v‖) + M * ‖ub t‖ * ‖v‖ := add_le_add i1 i2
      _ = (K * ‖f t‖ + M * ‖ub t‖) * ‖v‖ := by ring
  have key := sup_eLpNorm_bounds hT ub vb u_tt f hθ (norm_nonneg _) hM hB (by exact hz) hutt.1 hf
  -- convert to the final constant
  set S := Fn + ‖g‖ + ‖h‖ with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hsqE : Real.sqrt E ≤ (1 + Real.sqrt Q) * S := by
    have hsQ := Real.sqrt_nonneg Q
    have h1 : E ≤ (‖h‖ + Real.sqrt Q * ‖g‖ + Fn) ^ 2 := by
      have : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
      have := mul_nonneg (norm_nonneg h) (mul_nonneg hsQ (norm_nonneg g))
      have := mul_nonneg (norm_nonneg h) hFn0
      have := mul_nonneg (mul_nonneg hsQ (norm_nonneg g)) hFn0
      nlinarith
    calc Real.sqrt E ≤ ‖h‖ + Real.sqrt Q * ‖g‖ + Fn := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖h‖ + Real.sqrt Q * ‖g‖ + Fn)]
          exact Real.sqrt_le_sqrt h1
      _ ≤ (1 + Real.sqrt Q) * S := by
          rw [hSdef]
          have := mul_nonneg hsQ (norm_nonneg h); have := mul_nonneg hsQ hFn0
          have := mul_nonneg hsQ (norm_nonneg g)
          nlinarith [norm_nonneg g, norm_nonneg h]
  have hsqB : Real.sqrt B ≤ C0 * S := by
    rw [hBdef, Real.sqrt_mul hE0, hC0, mul_comm (Real.sqrt E), mul_assoc]
    exact mul_le_mul_of_nonneg_left hsqE (Real.sqrt_nonneg _)
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hreal : Real.sqrt B / Real.sqrt θ + Real.sqrt B +
      Real.sqrt T * (M * (Real.sqrt B / Real.sqrt θ)) + K * Fn ≤ Cr * S := by
    have e : Real.sqrt B / Real.sqrt θ + Real.sqrt B +
        Real.sqrt T * (M * (Real.sqrt B / Real.sqrt θ)) =
        Real.sqrt B * (1 + (1 + M * Real.sqrt T) / Real.sqrt θ) := by
      field_simp; ring
    rw [e, hCr]
    have h1 : 0 ≤ 1 + (1 + M * Real.sqrt T) / Real.sqrt θ := by positivity
    have h2 : K * Fn ≤ K * S := mul_le_mul_of_nonneg_left (by rw [hSdef]; linarith [norm_nonneg g, norm_nonneg h]) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hsqB h1]
  refine key.trans ?_
  have hfin : eLpNorm f 2 μ = ENNReal.ofReal Fn := (ENNReal.ofReal_toReal hf.2.ne).symm
  rw [hfin, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add hFn0 (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
  change _ ≤ ENNReal.ofReal Cr * _
  rw [← ENNReal.ofReal_mul hCrnn]
  exact ENNReal.ofReal_le_ofReal hreal

end HypMain

open HunterPDE.Hyperbolic MeasureTheory Set in
open scoped NNReal ENNReal in
theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (P : Coeffs n) (hA : Assumption71 Ω T P) :
    ∃ C : ℝ≥0, ∀ (f : ℝ → L2 n Ω), MemLp f 2 (volume.restrict (Ioo 0 T)) →
      ∀ (g : H10 n Ω) (h : L2 n Ω),
        ∃ (u : ℝ → H10 n Ω) (u_t : ℝ → L2 n Ω) (u_tt : ℝ → Hm1 n Ω),
          IsWeakSolution Ω T P f g h u u_t u_tt ∧
          (∀ (u' : ℝ → H10 n Ω) (u'_t : ℝ → L2 n Ω) (u'_tt : ℝ → Hm1 n Ω),
            IsWeakSolution Ω T P f g h u' u'_t u'_tt → ∀ t ∈ Icc 0 T, u' t = u t) ∧
          eLpNorm u ⊤ (volume.restrict (Ioo 0 T)) + eLpNorm u_t ⊤ (volume.restrict (Ioo 0 T)) +
              eLpNorm u_tt 2 (volume.restrict (Ioo 0 T)) ≤
            (C : ℝ≥0∞) * (eLpNorm f 2 (volume.restrict (Ioo 0 T)) + ‖g‖ₑ + ‖h‖ₑ) :=
  HypMain.main_thm Ω T P hA
