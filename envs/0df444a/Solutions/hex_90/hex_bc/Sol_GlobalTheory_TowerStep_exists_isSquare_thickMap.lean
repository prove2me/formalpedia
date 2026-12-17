-- Prove2me | solution 1 for GlobalTheory.TowerStep.exists_isSquare_thickMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:11:04.875898+00:00
-- url     : https://prove2.me/submissions/e1418c8d-c750-43b5-8c47-2c5a2d8a27ca

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxisTrivialLineBundleGroupPullbackStatement
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
import Definitions.hex_3f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftSquareZeroOfMumfordBundleStatement
import Definitions.hex_31.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordLambdaOfLocalQuotientStatement
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_f8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleThickeningSquareTheorem
import Theorems.hex_ad.hex_49.Thm_GlobalTheory_LamPull_exists_isSquare
import Theorems.hex_6d.hex_7d.Thm_GlobalTheory_SiegDesc_exists_isSquare
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_ZM_BuildAdd_exists_isSquare
import Theorems.hex_04.hex_2c.Thm_GlobalTheory_ZM_SiegPull_exists_isSquare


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
theorem _root_.solution : ∃ i₂ : (G2 (thickObj R (maximalIdeal R) e B)).left ⟶ (G2 (thickObj R (maximalIdeal R) (e + 1) B)).left,
    IsSquare (thickMap R (maximalIdeal R) e B) i₂ :=
  GlobalTheory.ZM.SiegPull.exists_isSquare (G := thickObj R (maximalIdeal R) (e + 1) B) (G' := thickObj R (maximalIdeal R) e B)
    (f := thickTrans R (maximalIdeal R) e) (pullback.lift_snd _ _ _)
end GlobalTheory.TowerStep
