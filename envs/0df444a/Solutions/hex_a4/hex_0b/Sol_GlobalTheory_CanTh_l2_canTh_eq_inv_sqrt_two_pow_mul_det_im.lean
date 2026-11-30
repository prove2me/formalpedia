-- Prove2me | solution 1 for GlobalTheory.CanTh.l2_canTh_eq_inv_sqrt_two_pow_mul_det_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:25:10.649524+00:00
-- url     : https://prove2.me/submissions/3cf61a74-6737-4224-baa3-06c701a80d69

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Theorems.hex_e4.hex_cf.Thm_GlobalTheory_CanTh_norm_canTh_realPt
import Theorems.hex_f3.hex_ec.Thm_GlobalTheory_ThetaNorm_integral_norm_sq_thetaChar
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d9.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_I2_avg_fd_cube
import Theorems.hex_17.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_I2_cubeIco_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


section
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
namespace GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
variable (a b : Fin g → ℝ)
private theorem norm_sq_eq_re_Hf (w : EuclideanSpace ℂ (Fin g)) : ‖w‖ ^ 2 = (Hf w w).re := by
  rw [EuclideanSpace.norm_sq_eq, Hf, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end
end GlobalTheory.CanTh
end

set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
variable (a b : Fin g → ℝ)
namespace GlobalTheory.CanTh
theorem _root_.solution : (torus hs hp φ hφ a b).l2 1 (fun v => canTh τ a b (φ v)) =
    (Real.sqrt (2 ^ g * (τ.map Complex.im).det))⁻¹ := by
  have hpt : ∀ x : Fin g ⊕ Fin g → ℝ,
      (torus hs hp φ hφ a b).ptN2 1 (fun v => canTh τ a b (φ v))
          ((sumBasis hs hp φ).equivFun.symm x) =
        ‖thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
            ((fun i => (x (.inl i) : ℂ)) + τ.mulVec (fun i => (x (.inr i) : ℂ)))‖ ^ 2 *
          Real.exp (-2 * Real.pi *
            ((fun i => x (.inr i)) ⬝ᵥ (τ.map Complex.im).mulVec (fun i => x (.inr i)))) := by
    intro x
    have hx : (sumBasis hs hp φ).equivFun.symm x = realCoord hs hp φ x := by
      simp [sumBasis, Module.Basis.map_equivFun]
    simp only [hx, GT.ptN2]
    rw [norm_sq_eq_re_Hf, hφ, apply_realCoord, Nat.cast_one, one_mul, norm_canTh_realPt hp,
      realPt_apply]
  have hfd : ZSpan.fundamentalDomain (torus hs hp φ hφ a b).b =
      ZSpan.fundamentalDomain (sumBasis hs hp φ) :=
    ZSpan.fundamentalDomain_reindex (b := sumBasis hs hp φ) _
  rw [GT.l2, hfd, avg_fd_cube, cubeIco_eq]
  simp_rw [hpt]
  exact GlobalTheory.ThetaNorm.integral_norm_sq_thetaChar g τ a b hs hp
end GlobalTheory.CanTh
