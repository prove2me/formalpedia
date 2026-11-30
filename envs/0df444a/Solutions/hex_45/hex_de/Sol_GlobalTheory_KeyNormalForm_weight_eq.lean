-- Prove2me | solution 1 for GlobalTheory.KeyNormalForm.weight_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:59:31.746643+00:00
-- url     : https://prove2.me/submissions/86bb9b39-1011-414e-b0c1-22b9672392dc

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_CanTh_dot_imInv_eq_hermForm_add
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
open Complex Matrix
variable {g : ℕ}
namespace GlobalTheory.KeyNormalForm
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (hp : (τ.map Complex.im).PosDef) (p q : Fin g → ℝ) (c t : ℂ)
    {z : Fin g → ℂ} (hz : z = (fun i => (p i : ℂ)) + τ.mulVec (fun i => (q i : ℂ))) :
    ‖c * (cexp (Real.pi / 2 * (z ⬝ᵥ (CanTh.imInv τ).mulVec z)) * t)‖ ^ 2 *
        Real.exp (-Real.pi * (hermForm (CanTh.imInv τ) z z).re) =
      ‖c‖ ^ 2 * (‖t‖ ^ 2 * Real.exp (-2 * Real.pi * (q ⬝ᵥ (τ.map Complex.im).mulVec q))) := by
  have h1 := CanTh.dot_imInv_eq_hermForm_add hp q p z
  rw [← hz] at h1
  have h2 : (z ⬝ᵥ fun i => (q i : ℂ)).im = q ⬝ᵥ (τ.map Complex.im).mulVec q := by
    rw [hz]
    simp [dotProduct, mulVec, mul_comm]
  have h3 : ((Real.pi : ℂ) / 2 * (z ⬝ᵥ (CanTh.imInv τ).mulVec z)).re =
      Real.pi / 2 * ((hermForm (CanTh.imInv τ) z z).re - 2 * (q ⬝ᵥ (τ.map Complex.im).mulVec q)) := by
    rw [h1, ← h2, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    simp [sub_eq_add_neg]
  rw [norm_mul, norm_mul, Complex.norm_exp, h3, mul_pow, mul_pow, ← Real.exp_nat_mul, _root_.mul_assoc,
    mul_right_comm (Real.exp _), ← Real.exp_add, mul_comm (Real.exp _)]
  congr 3
  push_cast
  ring
end GlobalTheory.KeyNormalForm
