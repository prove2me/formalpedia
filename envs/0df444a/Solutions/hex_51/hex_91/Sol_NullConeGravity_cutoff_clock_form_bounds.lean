-- Prove2me | solution 1 for NullConeGravity.cutoff_clock_form_bounds
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:05:08.783187+00:00
-- url     : https://prove2.me/submissions/f225fee7-4126-4db8-b097-fc1a4dbcd2c2

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Mathlib.Tactic.Ring

open MeasureTheory Set NullConeGravity
open scoped InnerProductSpace
noncomputable section

private theorem symbol_on_heat (c ξ : ℝ) :
    cutoffClockSymbol c (Real.exp (-ξ)) = Real.exp (min ξ c) := by
  by_cases h : ξ ≤ c
  · rw [cutoffClockSymbol, max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)),
      min_eq_left h, Real.exp_neg, inv_inv]
  · have h' : c ≤ ξ := (lt_of_not_ge h).le
    rw [cutoffClockSymbol, max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h')),
      min_eq_right h', Real.exp_neg, inv_inv]

/-- Lift the scalar bounds on the heat spectrum to the operator order. -/
private theorem weight_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : 0 ≤ T ∧ T ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    1 ≤ cfc (cutoffClockSymbol c) T ∧
      cfc (cutoffClockSymbol c) T ≤ algebraMap ℝ (H →L[ℂ] H) (Real.exp c) := by
  have hs := IsSelfAdjoint.of_nonneg hT.1
  have hp (t : ℝ) : 0 < max t (Real.exp (-c)) :=
    (Real.exp_pos _).trans_le (le_max_right ..)
  have hf : Continuous (cutoffClockSymbol c) := by
    change Continuous (fun t : ℝ => (max t (Real.exp (-c)))⁻¹)
    exact (continuous_id.max continuous_const).inv₀ (fun t => (hp t).ne')
  have ht := (CFC.le_one_iff (R := ℝ) T hs).mp hT.2
  constructor
  · apply one_le_cfc _ _ _ hf.continuousOn hs
    intro t h
    exact (one_le_inv₀ (hp t)).mpr (max_le (ht t h) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)))
  · apply cfc_le_algebraMap _ _ _ _ hf.continuousOn hs
    intro t _
    calc
      cutoffClockSymbol c t ≤ (Real.exp (-c))⁻¹ :=
        (inv_le_inv₀ (hp t) (Real.exp_pos _)).mpr (le_max_right ..)
      _ = Real.exp c := by rw [Real.exp_neg, inv_inv]

private theorem expectation_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →L[ℂ] H} (h : P ≤ Q) (x : H) :
    (inner ℂ x (P x)).re ≤ (inner ℂ x (Q x)).re := by
  have h' := ((ContinuousLinearMap.le_def P Q).mp h).re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x ((Q - P) x)).re at h'
  simpa [sub_apply, inner_sub_right] using h'

private theorem energy_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : 0 ≤ T ∧ T ≤ 1) (c : ℝ) (hc : 0 ≤ c) (z : H) :
    ‖z‖ ^ 2 ≤ cutoffFocusingEnergy c T z ∧ cutoffFocusingEnergy c T z ≤ Real.exp c * ‖z‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := weight_bounds T hT c hc
  let W := cfc (cutoffClockSymbol c) T
  let S := CFC.sqrt W
  have hW : 0 ≤ W := zero_le_one.trans hlo
  have hS : S.adjoint = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg W))
  have weight_id : S.adjoint * S = W := by rw [hS]; exact CFC.sqrt_mul_sqrt_self W hW
  have he : (inner ℂ z (W z)).re = cutoffFocusingEnergy c T z := by
    calc
      (inner ℂ z (W z)).re = (inner ℂ z (S.adjoint (S z))).re :=
        congrArg (fun B : H →L[ℂ] H => (inner ℂ z (B z)).re) weight_id.symm
      _ = (inner ℂ (S z) (S z)).re := congrArg Complex.re (S.adjoint_inner_right z (S z))
      _ = cutoffFocusingEnergy c T z := inner_self_eq_norm_sq (𝕜 := ℂ) (S z)
  have hz : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  constructor
  · simpa only [← he, one_apply_eq_self, hz, W] using expectation_mono hlo z
  · have heq : (inner ℂ z ((algebraMap ℝ (H →L[ℂ] H) (Real.exp c)) z)).re =
        Real.exp c * ‖z‖ ^ 2 := by
      change RCLike.re (inner ℂ z ((algebraMap ℝ (H →L[ℂ] H) (Real.exp c)) z)) = _
      rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ (Real.exp c) (1 : H →L[ℂ] H),
        smul_apply, one_apply_eq_self, inner_smul_right,
        RCLike.algebraMap_eq_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    simpa only [← he, heq, W] using expectation_mono hhi z

/-- The first moment kills the angular roots almost everywhere. The second
moment and positive corner area then kill the original vector. -/
private theorem density_root_injective {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Y} {ε : ℝ} (D : FixedAreaClockSector μ ε H) :
    Function.Injective (fun x : H => (CFC.sqrt D.totalDensity) x) := by
  have trivial (x : H) (hx : (CFC.sqrt D.totalDensity) x = 0) : x = 0 := by
    have hz : (∫ y, ‖angularRootAction (D.angularRoot y) x‖ ^ 2 ∂μ) = 0 := by
      simp [(D.firstMoment x).2, hx]
    have hy := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg ‖angularRootAction (D.angularRoot y) x‖)
      (D.firstMoment x).1).mp hz
    have hρ : ∀ᵐ y ∂μ, ‖D.density y x‖ ^ 2 = 0 := by
      filter_upwards [hy] with y h
      change ‖angularRootAction (D.angularRoot y) x‖ ^ 2 = 0 at h
      have hroot : angularRootAction (D.angularRoot y) x = 0 := by simpa using h
      have hv : D.density y x = 0 := by
        change angularRootAction (D.angularRoot y) (angularRootAction (D.angularRoot y) x) = 0
        rw [hroot]
        simp only [angularRootAction, dif_pos (D.angularRoot y).domain.zero_mem]
        exact (D.angularRoot y).toFun.map_zero
      simp [hv]
    have harea : D.area * ‖x‖ ^ 2 = 0 := by
      rw [← (D.fixedArea x).2, integral_congr_ae hρ]
      simp
    simpa using (mul_eq_zero.mp harea).resolve_left D.area_pos.ne'
  intro x y h
  change (CFC.sqrt D.totalDensity) x = (CFC.sqrt D.totalDensity) y at h
  apply sub_eq_zero.mp
  apply trivial
  rw [map_sub, h, sub_self]

private theorem density_root_dense {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Y} {ε : ℝ} (D : FixedAreaClockSector μ ε H)
    (hi : Function.Injective (fun x : H => (CFC.sqrt D.totalDensity) x)) :
    DenseRange (fun x : H => (CFC.sqrt D.totalDensity) x) := by
  let R := CFC.sqrt D.totalDensity
  have hker : R.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hs : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  change Dense (R.toLinearMap.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    R.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hs, hker]

private theorem inverse_on_domain {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Y} {ε : ℝ} (D : FixedAreaClockSector μ ε H) (ψ : D.formDomain) :
    (CFC.sqrt D.totalDensity) (D.inverseDensityRoot ψ) = (ψ : H) := by
  let R := (CFC.sqrt D.totalDensity).toLinearMap
  have hi := (R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun hi ψ)

theorem solution {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ} (D : FixedAreaClockSector μ ε H)
    (hε : ε ∈ Icc 0 1) (c : ℝ) (hc : 0 ≤ c) :
    (∀ ξ : ℝ, cutoffClockSymbol c (Real.exp (-ξ)) = Real.exp (min ξ c)) ∧
    (∀ ξ : ℝ, Real.sqrt (cutoffClockSymbol c (Real.exp (-ξ))) = Real.exp (min ξ c / 2)) ∧
    Function.Injective (fun x : H => (CFC.sqrt D.totalDensity) x) ∧
    DenseRange (fun x : H => (CFC.sqrt D.totalDensity) x) ∧
    ∀ ψ : D.formDomain, let φ := D.inverseDensityRoot ψ
      (CFC.sqrt D.totalDensity) φ = (ψ : H) ∧
      Integrable (fun p : Y × ℝ => cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 φ))
        (μ.prod (volume.restrict (Ioc ε 1))) ∧
      (1 - ε) * D.area * ‖φ‖ ^ 2 ≤ cutoffClockForm D c ψ ∧
      cutoffClockForm D c ψ ≤ (1 - ε) * D.area * Real.exp c * ‖φ‖ ^ 2 := by
  have hi := density_root_injective D
  refine ⟨symbol_on_heat c, ?_, hi, density_root_dense D hi, ?_⟩
  · intro ξ
    rw [symbol_on_heat, Real.exp_half]
  intro ψ
  let φ := D.inverseDensityRoot ψ
  let ν := volume.restrict (Ioc ε (1 : ℝ))
  let g (p : Y × ℝ) := ‖D.density p.1 φ‖ ^ 2
  let q (p : Y × ℝ) := cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 φ)
  have hg : Integrable g (μ.prod ν) := (D.fixedArea φ).1.comp_fst ν
  have hu : Integrable (fun p => Real.exp c * g p) (μ.prod ν) := hg.const_mul _
  have hmem : ∀ᵐ p : Y × ℝ ∂μ.prod ν, p.2 ∈ Ioc ε 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae (ae_restrict_mem measurableSet_Ioc)
  have hb : ∀ᵐ p ∂μ.prod ν, g p ≤ q p ∧ q p ≤ Real.exp c * g p := by
    filter_upwards [hmem] with p hp
    exact energy_bounds _ (D.heat_bounds _ _ hp) c hc _
  have hq : Integrable q (μ.prod ν) := hu.mono' (D.measurable_energy c hc φ) (by
    filter_upwards [hb] with p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans hp.1)] using hp.2)
  -- The affine integral contributes its length and the angular integral gives (4.25).
  have hgint : (∫ p, g p ∂μ.prod ν) = (1 - ε) * D.area * ‖φ‖ ^ 2 := by
    dsimp only [g, ν]
    rw [integral_fun_fst (μ := μ) (ν := volume.restrict (Ioc ε 1)) (fun y : Y => ‖D.density y φ‖ ^ 2),
      measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hε.2,
      (D.fixedArea φ).2, smul_eq_mul]
    ring
  refine ⟨inverse_on_domain D ψ, hq, ?_, ?_⟩
  · rw [← hgint]
    exact integral_mono_ae hg hq (hb.mono fun p hp => hp.1)
  · calc
      cutoffClockForm D c ψ ≤ ∫ p, Real.exp c * g p ∂μ.prod ν :=
        integral_mono_ae hq hu (hb.mono fun p hp => hp.2)
      _ = (1 - ε) * D.area * Real.exp c * ‖φ‖ ^ 2 := by rw [integral_const_mul, hgint]; ring

end
