-- Prove2me | solution 1 for GlobalTheory.KeyNormalForm.weight_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:23.515938+00:00
-- url     : https://prove2.me/submissions/b61425d5-1431-452b-8612-9b1ad45fd493

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
import Theorems.hex_55.hex_84.Thm_GlobalTheory_AppellHumbertTrivial_re_hermForm_add_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
open Complex Matrix
variable {g : ℕ}
namespace GlobalTheory.KeyNormalForm
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) {k t : ℂ} (hk : ‖k‖ = 1)
    (z l : Fin g → ℂ) :
    ‖(k * cexp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l)) ^ 1 * t‖ ^ 2 *
        Real.exp (-Real.pi * (hermForm Hm (z + l) (z + l)).re) =
      ‖t‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re) := by
  have h3 : ((Real.pi : ℂ) * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l).re =
      Real.pi * (hermForm Hm z l).re + Real.pi / 2 * (hermForm Hm l l).re := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  rw [pow_one, norm_mul, norm_mul, hk, _root_.one_mul, Complex.norm_exp, h3,
    AppellHumbertTrivial.re_hermForm_add_self hH, mul_pow, ← Real.exp_nat_mul,
    mul_right_comm (Real.exp _), ← Real.exp_add, mul_comm (Real.exp _)]
  congr 2
  push_cast
  ring
end GlobalTheory.KeyNormalForm
