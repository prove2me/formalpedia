-- Prove2me | solution 1 for GlobalTheory.ThetaHol.ratio_eq_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:25:37.049461+00:00
-- url     : https://prove2.me/submissions/89759640-ddda-4320-8325-977a890e22a6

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
import Theorems.hex_67.hex_f0.Thm_GlobalTheory_ThetaHol_ratio_cj
import Theorems.hex_78.hex_af.Thm_GlobalTheory_ThetaHol_pointwiseNorm_canonicalTheta_eq_sq_thetaConstant
import Theorems.hex_fd.hex_f4.Thm_GlobalTheory_ThetaHol_norm_det_hMat
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ThetaHol_isOrtho_adapted
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_ThetaHol_exists_equiv
import Theorems.hex_56.hex_be.Thm_GlobalTheory_ThFr_frameTorus_ka
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : DataX E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
namespace GlobalTheory.ThetaHol
theorem _root_.solution (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X.toData bas) {x : Frame X.Ψ r}
    (A : TorusAt X.toData x) {a b : Fin g → ℝ}
    (hab : ∀ m, canMult a b (fun i => m (.inl i)) (fun i => m (.inr i)) = A.T.eps (A.φ (bas m)))
    (v : Fin r → E) (a' b' : Fin g → ℝ)
    (hv : hMat X.toData bas idx (adapted A) *ᵥ (per X.toData (adapted A) v ∘ idx) =
      (fun i => (b' i : ℂ)) + tauMat X.toData bas idx (adapted A) *ᵥ fun i => (a' i : ℂ)) :
    A.T.ptN2 1 A.s (fun _ => A.φ v) / A.T.l2 1 A.s =
      √(2 ^ g / ∏ τ, X.c τ ^ r) * ‖thetaChar (tauMat X.toData bas idx (adapted A))
        (fun i => ((a + a') i : ℂ)) (fun i => ((b + b') i : ℂ)) 0‖ ^ 2 *
        ‖(hMat X.toData bas idx (adapted A)).det‖ := by
  have ho := isOrtho_adapted A
  obtain ⟨e, he⟩ := exists_equiv A
  have hcj (w) : cj A.T (idx.trans e) (A.φ w) =
      scaleUp X.toData idx (per X.toData (adapted A) w ∘ idx) := by
    ext i
    exact he w (idx i)
  have hL : ∀ y, y ∈ A.T.L ↔ cj A.T (idx.trans e) y ∈ lat (frameTorus idx hs ho a b).b := by
    intro y
    rw [A.lat, mem_lat_frameTorus]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [← hcj, (cj A.T (idx.trans e)).injective.eq_iff, eq_comm]
  have hka : ∀ y ∈ A.T.L, (frameTorus idx hs ho a b).ka (cj A.T (idx.trans e) y) = A.T.eps y := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := (A.lat y).1 hy
    obtain ⟨m, hm⟩ := bas.surjective ⟨w, hw⟩
    obtain rfl : w = bas m := by rw [hm]
    rw [hcj, ← hab, ← frameTorus_ka idx hs ho a b]
    congr 5
    exact congrArg bas (Sum.elim_comp_inl_inr m).symm
  rw [ratio_cj hL hka (canSec_mem_Sec idx hs ho a b) (l2_canSec_pos idx hs ho a b).ne'
    A.s_mem A.s_ne, hcj, pointwiseNorm_canonicalTheta_eq_sq_thetaConstant idx hs ho a b a' b' _ hv, l2_canSec_eq_inv_sqrt_two_pow_mul_det_im, div_inv_eq_mul,
    norm_det_hMat idx hs ho]
  ring
end GlobalTheory.ThetaHol
