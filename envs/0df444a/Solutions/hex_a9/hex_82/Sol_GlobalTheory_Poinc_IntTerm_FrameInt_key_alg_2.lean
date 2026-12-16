-- Prove2me | solution 2 for GlobalTheory.Poinc.IntTerm.FrameInt.key_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:44:53.948599+00:00
-- url     : https://prove2.me/submissions/f1ce1378-c336-40ca-93ad-c3bf6bbb0340

import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_fe.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMulIsoUniformisationGenericFibreOneConStatement
import Definitions.hex_c7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedFrameRatioIntegralFrameChartIndependeStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFrameEqConstMulIntegralGenerator
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntTerm GlobalTheory.Poinc.IntTerm.FrameInt
open GlobalTheory.UT.CoefBasic GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V]
theorem _root_.solution {M : Type} [CommGroup M] (n : ℤ) (B0 Bx Cc W0 Wx α0 αx R E Cu0 Cu1 g F Cl : M)
    (a₁ : B0 = Cc * (W0 ^ n * W0⁻¹ * α0)) (a₂ : Bx = Cc * (Wx ^ n * W0⁻¹ * αx)) (a₃ : α0 = R ^ n * R⁻¹)
    (a₄ : E ^ n = αx * R) (a₅ : B0 = Cu0 * g ^ (n - 1)) (a₆ : Bx * g = Cu1 * F ^ n) (a₇ : Cl = W0 * R * g⁻¹) :
    (Wx * E) ^ n = (Cl * F) ^ n * (Cu1 * Cu0⁻¹) := by
  have hCu0 : Cu0 = B0 * (g ^ (n - 1))⁻¹ := eq_mul_inv_of_mul_eq a₅.symm
  have hCu1 : Cu1 = Bx * g * (F ^ n)⁻¹ := eq_mul_inv_of_mul_eq a₆.symm
  rw [hCu0, hCu1, a₇, a₁, a₂, a₃]
  simp only [mul_zpow, inv_zpow, zpow_sub_one, a₄]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
