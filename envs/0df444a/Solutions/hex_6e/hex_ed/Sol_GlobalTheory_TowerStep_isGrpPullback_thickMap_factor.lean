-- Prove2me | solution 1 for GlobalTheory.TowerStep.isGrpPullback_thickMap_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:10:58.72497+00:00
-- url     : https://prove2.me/submissions/028605ec-ef26-42a1-95e1-dd26d054ca4f

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxisTrivialLineBundleGroupPullbackStatement
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
import Definitions.hex_3f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftSquareZeroOfMumfordBundleStatement
import Definitions.hex_31.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordLambdaOfLocalQuotientStatement
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_f8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleThickeningSquareTheorem
import Theorems.hex_62.hex_04.Thm_GlobalTheory_FormalTower_isGrpPullback_thickMap
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_PreUnifLocal_isGrpPullback_thickMap
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_UU_TowerEx_isGrpPullback_thickMap
import Theorems.hex_2e.hex_01.Thm_GlobalTheory_WeightPoint_isGrpPullback_thickMap
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_WtTower_isGrpPullback_thickMap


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
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory GlobalTheory.TowerStep
variable (R : Type) [CommRing R] [IsLocalRing R] (B : Over (Sp R)) [GrpObj B] [IsCommMonObj B] (e : ℕ)
namespace GlobalTheory.TowerStep
theorem _root_.solution : IsGrpPullback (thickObj R (maximalIdeal R) e B) (thickObj R (maximalIdeal R) (e + 1) B)
    (spMap (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))) :
      R ⧸ maximalIdeal R ^ (e + 1 + 1) →+* R ⧸ maximalIdeal R ^ (e + 1))) (thickMap R (maximalIdeal R) e B) :=
  GlobalTheory.WtTower.isGrpPullback_thickMap (maximalIdeal R) B e
end GlobalTheory.TowerStep
