-- Prove2me | solution 1 for GlobalTheory.LamF.prod_ofFn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:28:46.47511+00:00
-- url     : https://prove2.me/submissions/19e88dbb-9325-4a71-bfcb-3332bfcd9e30

import Mathlib
import Definitions.hex_ab.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieEigenbasisGenericFibreCmTripleStatement
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_97.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_BarEqOfLamEqMultiplier
import Definitions.hex_bf.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHomsStatement
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommonDenominatorOfValuationLeOne
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
import Definitions.hex_56.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingIffOfCubeLBPairingIsoStatement
import Definitions.hex_11.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRosatiActionWeilPairingBalancedTripleStatement
import Definitions.hex_b2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMetrisedLineOfLieVectorStatement
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
import Definitions.hex_16.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MapRtEqNegIff
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLamObjGoodOfCmObj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
noncomputable section
open GlobalTheory GlobalTheory.LamF
namespace GlobalTheory.LamF
theorem _root_.solution {M : Type} [Monoid M] {p q : ℕ} (f : Fin p ⊕ Fin q → M) :
    (List.ofFn fun i : Fin (p + q) => f (finSumFinEquiv.symm i)).prod =
      (List.ofFn fun i => f (Sum.inl i)).prod * (List.ofFn fun i => f (Sum.inr i)).prod := by
  rw [List.ofFn_add, List.prod_append]
  congr 2
  · congr 1
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_castAdd i)
  · congr 1
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_natAdd i)
end GlobalTheory.LamF
