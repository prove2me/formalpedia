-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.isSemisimplificationOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:14.879122+00:00
-- url     : https://prove2.me/submissions/2fb50b16-1f18-4f98-9a3f-de8e9d1b182f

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
import Theorems.hex_54.hex_d6.Thm_GlobalTheory_T_charpoly_eq_of_semisimplification
import Theorems.hex_9b.hex_20.Thm_GlobalTheory_T_semisimplification_of_linear_equiv
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_T_semisimplification_unique_up_to_conj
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
variable {k Γ : Type} [Field k] [Group Γ]
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution (hBN : BrauerNesbitt) {W V : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (s : Representation k Γ W) (ρ : Representation k Γ V) :
    IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf s ρ ↔
      IsSS s ∧ ∀ g, LinearMap.charpoly (s g) = LinearMap.charpoly (ρ g) := by
  refine ⟨fun h => ⟨h.1, GlobalTheory.T.charpoly_eq_of_semisimplification s ρ h⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨s', hs'⟩ := GlobalTheory.T.exists_semisimplification' ρ
  obtain ⟨e, he⟩ := GlobalTheory.T.semisimplification_unique_up_to_conj hBN s s' h1 hs'.1 (fun g => (h2 g).trans (GlobalTheory.T.charpoly_eq_of_semisimplification s' ρ hs' g).symm)
  exact GlobalTheory.T.semisimplification_of_linear_equiv s s' ρ e he hs'
end GlobalTheory.ConstituentsCompare
