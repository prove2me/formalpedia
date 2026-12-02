-- Prove2me | solution 1 for GlobalTheory.ThetaHol.normalised_theta_norm_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:27:29.799168+00:00
-- url     : https://prove2.me/submissions/01f4d99f-0060-4c62-b72a-e779336b4923

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_ee.hex_08.Thm_GlobalTheory_ThetaHol_exists_isSympl
import Theorems.hex_d5.hex_99.Thm_GlobalTheory_ThetaHol_exists_coord
import Theorems.hex_d4.hex_2b.Thm_GlobalTheory_ThetaHol_det_hMat_weight
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ThetaHol_isOrtho_adapted
import Theorems.hex_64.hex_41.Thm_GlobalTheory_ThetaHol_exists_adapted_eq
import Theorems.hex_bd.hex_3a.Thm_GlobalTheory_ThetaHol_exists_char_at
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_ThetaHol_ratio_eq_theta
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_06.hex_77.Thm_GlobalTheory_CanTh_differentiableOn_thetaChar
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_ThFr_differentiableOn_det_hMat
import Theorems.hex_9c.hex_ce.Thm_GlobalTheory_ThFr_differentiableOn_tauMat
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_ThFr_isUnit_det_hMat
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_6f.hex_d8.Thm_GlobalTheory_TorusCoord_c_pos
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_48.hex_84.Thm_GlobalTheory_torusAt_eps_indep
import Theorems.hex_fa.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_pnorm_orth
import Theorems.hex_f6.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_pnorm_rmul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
namespace GlobalTheory.ThetaHol
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : DataX E r), (∃ w0 : 𝓞 E, ∀ u ∈ X.Λ, ∀ v ∈ X.Λ, ∃ k : ℤ, Algebra.trace ℚ E (X.ξ0 * herm X.Gm u (((w0 : E) - cc (w0 : E)) • v)) - Algebra.trace ℚ E (X.ξ0 * herm X.Gm u v) = 2 * k) → ∃ (Θ : (Fin r → E) → Frame X.Ψ r → ℂ) (D : Frame X.Ψ r → ℂ) (κ : ℝ), 0 < κ ∧ (∀ v, DifferentiableOn ℂ (Θ v) X.dom) ∧ DifferentiableOn ℂ D X.dom ∧ (∀ x ∈ X.dom, D x ≠ 0) ∧ ∀ x ∈ X.dom, ∀ (A : TorusAt X.toData x) (v : Fin r → E), A.T.ptN2 1 A.s (fun _ => A.φ v) / A.T.l2 1 A.s = κ * ‖Θ v x‖ ^ 2 * ‖D x‖ * X.nfac (fun _ j => if X.p0 ≤ (j : ℕ) then 1 else -1) x := by
  intro E _ _ _ r X hw
  obtain ⟨bas, hs⟩ := exists_isSympl X
  let idx : Fin (X.Ψ.card * r) ≃ X.Ψ × Fin r := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin (X.Ψ.card * r) → ℝ, ∀ x (A : TorusAt X.toData x) m,
      canMult a b (fun i => m (.inl i)) (fun i => m (.inr i)) = A.T.eps (A.φ (bas m)) := by
    by_cases h : ∃ x, Nonempty (TorusAt X.toData x)
    · obtain ⟨x₀, ⟨A₀⟩⟩ := h
      obtain ⟨a, b, hab⟩ := exists_char_at hs A₀
      refine ⟨a, b, fun x A m => ?_⟩
      have h1 := torusAt_eps_indep E r X hw x₀ x A₀ A 1 ⟨by simp, by simp⟩ _ (bas m).2
      rw [Units.val_one, one_mulVec] at h1
      rw [hab, h1]
    · exact ⟨0, 0, fun x A => (h ⟨x, ⟨A⟩⟩).elim⟩
  choose a' b' hv using exists_coord idx hs
  refine ⟨fun v x => thetaChar (tauMat X.toData bas idx x) (fun i => ((a + a' v) i : ℂ))
      (fun i => ((b + b' v) i : ℂ)) 0, fun x => (hMat X.toData bas idx x).det,
    √(2 ^ (X.Ψ.card * r) / ∏ τ, X.c τ ^ r), Real.sqrt_pos.2 (div_pos (by positivity)
      (Finset.prod_pos fun τ _ => pow_pos (ThFr.c_pos _ τ) r)), fun v => ?_,
    differentiableOn_det_hMat idx hs, fun x hx => (isUnit_det_hMat idx hs hx).ne_zero,
    fun x hx A v => ?_⟩
  · exact differentiableOn_thetaChar (Z := fun _ => 0) (differentiableOn_tauMat idx hs)
      (differentiableOn_const _) (fun x hx => mem_thetaDomain (tauMat_im_posDef idx hs hx)) _ _
  · have ho := isOrtho_adapted A
    obtain ⟨u, hu, hA⟩ := exists_adapted_eq A
    have h1 := FrameDegreeData.pnorm_rmul X.toData _ (fun x => (hMat X.toData bas idx x).det)
      (fun y _ _ hb => det_hMat_weight idx y hb) x hx u hu
    rw [← hA, AR.Up.IC.pnorm_orth X.toData _ _ ho] at h1
    rw [ratio_eq_theta idx hs A (hab x A) v _ _ (hv v _ (mem_dom_of_isOrtho ho)), h1, hA,
      tauMat_rmul bas idx x hu, mul_assoc _ ‖_‖]
    rfl
end GlobalTheory.ThetaHol
