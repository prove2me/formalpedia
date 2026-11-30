-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.residualCommon_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:06.203832+00:00
-- url     : https://prove2.me/submissions/3fad8388-c6f6-4c39-866a-b2a80172872b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_36.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstituentShape
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
import Definitions.hex_d7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOfStatement
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationUniqueUpToConjStatement
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationOfLinearEquivStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSupStatement
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimpleStatement
import Definitions.hex_be.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMapStatement
import Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimpleStatement
import Definitions.hex_89.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrredOfAbsIrrStatement
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjectiveStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionFieldStatement
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuousStatement
import Definitions.hex_92.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtensionStatement
import Definitions.hex_0c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlacesStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSSRepMapOfAbsIrrDistinct
import Theorems.hex_ae.hex_73.Thm_GlobalTheory_ConstituentsCompare_isSemisimplificationOf_iff
import Theorems.hex_ac.hex_58.Thm_GlobalTheory_ConstituentsCompare_cpol_mapRep
import Theorems.hex_06.hex_d0.Thm_GlobalTheory_ConstituentsCompare_cpol_point
import Theorems.hex_0d.hex_9f.Thm_GlobalTheory_ConstituentsCompare_charpoly_redK
import Theorems.hex_db.hex_c0.Thm_GlobalTheory_ConstituentsCompare_residualSame_of_common
import Theorems.hex_54.hex_d6.Thm_GlobalTheory_T_charpoly_eq_of_semisimplification
import Theorems.hex_7b.hex_10.Thm_P2M_GlobalTheory_T_exists_semisimplification__dfe995279afd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstituentsCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Polynomial Formalism.ConjugateSelfDual
variable (D : D7) (i : D.nd.Loc)
variable {D i}
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution (hBN : BrauerNesbitt) (hd : FrobDense D i) :
    IndefiniteRowSideFullHecke.SemisimplificationConstituents.ResidualCommon D i ↔
      ∀ r, GoodR D.nd i r → IndefiniteRowSideFullHecke.ResidualConstituentShape.ResidualSame D.nd i r := by
  refine ⟨residualSame_of_common, fun h => ?_⟩
  by_cases h0 : ∃ r₀, GoodR D.nd i r₀
  · obtain ⟨r₀, hr₀⟩ := h0
    obtain ⟨x₀⟩ : Nonempty (D.nd.X i) := inferInstance
    obtain ⟨s, hs⟩ := GlobalTheory.T.exists_semisimplification' (IndefiniteRowSideFullHecke.SemisimplificationConstituents.redK D i (r₀ x₀))
    refine ⟨s, fun r hr x => (isSemisimplificationOf_iff hBN _ _).2 ⟨hs.1, fun g => ?_⟩⟩
    rw [GlobalTheory.T.charpoly_eq_of_semisimplification _ _ hs g, charpoly_redK, charpoly_redK, h r₀ hr₀ x₀ x g]
    unfold redRep
    rw [cpol_mapRep, cpol_mapRep, cpol_point hd (hr₀ x) (hr x)]
  · exact ⟨1, fun r hr => absurd ⟨r, hr⟩ h0⟩
end GlobalTheory.ConstituentsCompare
