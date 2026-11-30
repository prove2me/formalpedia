-- Prove2me | solution 1 for GlobalTheory.DenseCubeExt.appTop_injective_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:32:16.896874+00:00
-- url     : https://prove2.me/submissions/0768ac5a-a6fc-45ec-b2e2-f338d8315519

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueGeneratorExtendDenseProOpenStatement
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DenseCubeExt
open GlobalTheory.CubTransport GlobalTheory.PolExtension GlobalTheory.CechPic
namespace GlobalTheory.DenseCubeExt
theorem _root_.solution {S U T : Scheme.{0}} [IsLocallyNoetherian S] (hS : Geo.Tor.IsNormalScheme S)
    (j : U ⟶ S) [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (q : T ⟶ S) [Smooth q] :
    Function.Injective (pullback.fst q j).appTop.hom := by
  have := GlobalTheory.IsNormalScheme.of_pred hS
  have := GlobalTheory.isNormalScheme_of_smooth q
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  exact (pullback.fst q j).app_injective ⊤
end GlobalTheory.DenseCubeExt
