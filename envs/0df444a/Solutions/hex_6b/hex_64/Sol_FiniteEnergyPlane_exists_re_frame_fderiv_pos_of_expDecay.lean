-- Prove2me | solution 1 for FiniteEnergyPlane.exists_re_frame_fderiv_pos_of_expDecay
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:07:29.05477+00:00
-- url     : https://prove2.me/submissions/b61538a0-0553-4c8d-a35a-1037ebee17fa

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

namespace TUBS

lemma scale_pos (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

lemma exp_smul_proj (H : V 1 → ℝ) (y : V 1) : Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := scale_pos H y
  simp only [aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma norm_cylEndAt_sub (w : ℂ) (s t : ℝ) :
    ‖cylEndAt w s t - w‖ = Real.exp (-(2 * π * s)) := by
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show (-(2 * π * t : ℝ) : ℂ) * Complex.I = ((-(2 * π * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma exists_cylEndAt_eq {w z : ℂ} (h : 0 < ‖z - w‖) :
    ∃ t : ℝ, cylEndAt w (-Real.log ‖z - w‖ / (2 * π)) t = z := by
  refine ⟨-Complex.arg (z - w) / (2 * π), ?_⟩
  simp only [cylEndAt, cwLoop]
  rw [show -(2 * π * (-Real.log ‖z - w‖ / (2 * π))) = Real.log ‖z - w‖ by field_simp,
    Real.exp_log h, show (2 * π * (-Complex.arg (z - w) / (2 * π)) : ℝ) = -Complex.arg (z - w) by
      field_simp]
  rw [show (-((-Complex.arg (z - w) : ℝ) : ℂ)) * Complex.I = (Complex.arg (z - w) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  ring

lemma hasDerivAt_cylEndAt (w : ℂ) (s t : ℝ) :
    HasDerivAt (fun s => cylEndAt w s t) ((-(2 * π)) • (cylEndAt w s t - w)) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(2 * π * s)))
      (Real.exp (-(2 * π * s)) * (-(2 * π))) s := by
    have := (((hasDerivAt_id s).const_mul (2 * π)).neg).exp
    simpa using this
  have h2 := ((h1.ofReal_comp).mul_const
    (Complex.exp (-(2 * π * t : ℝ) * Complex.I))).const_add w
  refine (show HasDerivAt (fun s => cylEndAt w s t) _ s from h2).congr_deriv ?_
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, Complex.real_smul]
  push_cast; ring

/-- exponentials are eventually small -/
lemma exists_exp_small {b : ℝ} (hb : 0 < b) (C ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≥ S, C * Real.exp (-(b * s)) < ε := by
  have ht : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)).const_mul C
  rw [mul_zero] at ht
  exact eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))

/-- The `s`-derivative of a decaying map is eventually small. -/
lemma exists_deriv_small {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {b : ℝ} (hb : 0 < b) (hf : ExpDecayCInfty f b) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∃ y : F, ‖y‖ < ε ∧ HasDerivAt (fun s => f (s, t)) y s := by
  obtain ⟨⟨s₀, hs₀⟩, hl⟩ := hf
  obtain ⟨C, s₁, hC⟩ := hl 1
  obtain ⟨S, hS⟩ := exists_exp_small hb C ε hε
  refine ⟨max (max s₁ S) (s₀ + 1), fun s hs t => ⟨fderiv ℝ f (s, t) (1, 0), ?_, ?_⟩⟩
  · have h1 := hC s ((le_max_left _ _).trans ((le_max_left _ _).trans hs)) t
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := hS s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
    calc ‖fderiv ℝ f (s, t) (1, 0)‖ ≤ ‖fderiv ℝ f (s, t)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f (s, t)‖ := by simp
      _ < ε := h1.trans_lt h2
  · have hs' : s₀ < s := by linarith [le_max_right (max s₁ S) (s₀ + 1)]
    have hd : DifferentiableAt ℝ f (s, t) :=
      (hs₀.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (s, t) ∈ Ioi s₀ ×ˢ univ from ⟨hs', trivial⟩))).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem sgn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1) (w : ℂ) (r₁ : ℝ)
    (hr₁ : 0 < r₁)
    (hu : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → DifferentiableAt ℝ u z ∧ u z ≠ 0)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (X : ℝ → V 1)
    (hA : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + T * p.1 - d) b)
    (hW : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u (cylEndAt w) p - X p.2) b)
    (Ψ : V 1 → V 1 →L[ℝ] ℂ × ℂ) (hΨ : ContinuousOn Ψ (energySurface H))
    (hΨx : ∀ x ∈ energySurface H, (Ψ x x).1 = 1 / 2) :
    ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      0 < (Ψ (proj H (u z)) (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w))).1.re := by
  obtain ⟨K, hK⟩ := ((isCompact_energySurface H hH).image_of_continuousOn hΨ.norm).bddAbove
  have hK' : ∀ x ∈ energySurface H, ‖Ψ x‖ ≤ max K 0 := fun x hx =>
    (hK ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  set K' := max K 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  set δ : ℝ := T / (2 * (1 + K')) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨S₁, hS₁⟩ := exists_deriv_small hb hA δ hδ0
  obtain ⟨S₂, hS₂⟩ := exists_deriv_small hb hW δ hδ0
  refine ⟨min r₁ (Real.exp (-(2 * π * (max S₁ S₂)))), lt_min hr₁ (Real.exp_pos _),
    fun z h0 hz => ?_⟩
  obtain ⟨t, ht⟩ := exists_cylEndAt_eq h0
  set s := -Real.log ‖z - w‖ / (2 * π) with hs
  have hsS : max S₁ S₂ ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]
    have := (Real.log_lt_iff_lt_exp h0).2 (hz.trans_le (min_le_right _ _))
    linarith
  obtain ⟨a', ha', hda⟩ := hS₁ s ((le_max_left _ _).trans hsS) t
  obtain ⟨x', hx', hdx⟩ := hS₂ s ((le_max_right _ _).trans hsS) t
  obtain ⟨hud, hu0⟩ := hu z h0 (hz.trans_le (min_le_left _ _))
  have hda' : HasDerivAt (fun s => endA H u (cylEndAt w) (s, t)) (a' - T) s := by
    have h1 : HasDerivAt (fun s : ℝ => T * s - d) T s := by
      simpa using ((hasDerivAt_id s).const_mul T).sub_const d
    refine (hda.sub h1).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  have hdx' : HasDerivAt (fun s => endW H u (cylEndAt w) (s, t)) x' s := by
    refine (hdx.add_const (X t)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp
  have e1 := ((hda'.const_mul 2).exp).smul hdx'
  have e2 : HasDerivAt (fun s => u (cylEndAt w s t))
      (fderiv ℝ u z ((-(2 * π)) • (z - w))) s := by
    have h1 : HasFDerivAt u (fderiv ℝ u z) (cylEndAt w s t) := by rw [ht]; exact hud.hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hasDerivAt_cylEndAt w s t)
    rwa [ht] at h2
  have e3 : (fun s => Real.exp (2 * endA H u (cylEndAt w) (s, t)) •
      endW H u (cylEndAt w) (s, t)) = fun s => u (cylEndAt w s t) :=
    funext fun s => exp_smul_proj H _
  have e1' := e1.congr_of_eventuallyEq
    (Eventually.of_forall fun s => (congrFun e3 s).symm : (fun s => u (cylEndAt w s t)) =ᶠ[𝓝 s] _)
  have e4 := e1'.unique e2
  have hA1 : endA H u (cylEndAt w) (s, t) = aCoord H (u z) := by simp only [endA, ht]
  have hW1 : endW H u (cylEndAt w) (s, t) = proj H (u z) := by simp only [endW, ht]
  rw [hA1, hW1] at e4
  set x := proj H (u z) with hx
  have hxS : x ∈ energySurface H := proj_mem_energySurface H hH _ hu0
  have hkey : (-(2 * π)) • (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w)) =
      x' + (2 * (a' - T)) • x := by
    rw [smul_comm, ← map_smul, ← e4, smul_add, smul_smul, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h5 := congrArg (fun v => (Ψ x v).1.re) hkey
  simp only [map_add, map_smul, Prod.smul_fst, Prod.fst_add, Complex.add_re, Complex.smul_re,
    hΨx x hxS, smul_eq_mul] at h5
  have h6 : |(Ψ x x').1.re| ≤ K' * δ := by
    calc |(Ψ x x').1.re| ≤ ‖(Ψ x x').1‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Ψ x x'‖ := norm_fst_le _
      _ ≤ ‖Ψ x‖ * ‖x'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K' * δ := mul_le_mul (hK' x hxS) hx'.le (norm_nonneg _) hK0
  have h7 : |a'| < δ := ha'
  have h8 : δ * (1 + K') = T / 2 := by rw [hδ]; field_simp
  have h9 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [h9] at h5
  have h10 := (abs_le.1 h6).2
  have h11 := (abs_lt.1 h7).2
  have hpi := Real.pi_pos
  by_contra hneg
  push_neg at hneg
  have : 0 ≤ -(2 * π) *
      (Ψ x (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w))).1.re := by
    nlinarith
  simp only [map_smul, Prod.smul_fst, Complex.smul_re, smul_eq_mul] at this
  nlinarith

end TUBS

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V 1) (w : ℂ) (r₁ : ℝ) (hr₁ : 0 < r₁)
    (hu : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → DifferentiableAt ℝ u z ∧ u z ≠ 0)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (X : ℝ → V 1)
    (hA : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + T * p.1 - d) b)
    (hW : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u (cylEndAt w) p - X p.2) b)
    (Ψ : V 1 → V 1 →L[ℝ] ℂ × ℂ) (hΨ : ContinuousOn Ψ (energySurface H))
    (hΨx : ∀ x ∈ energySurface H, (Ψ x x).1 = 1 / 2) :
    ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      0 < (Ψ (proj H (u z)) (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w))).1.re :=
  TUBS.sgn H hH u w r₁ hr₁ hu T d b hT hb X hA hW Ψ hΨ hΨx
