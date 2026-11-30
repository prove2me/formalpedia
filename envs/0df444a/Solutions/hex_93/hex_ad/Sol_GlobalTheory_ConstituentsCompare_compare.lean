-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:30:38.999383+00:00
-- url     : https://prove2.me/submissions/77f2143f-7aa3-4d6a-867e-e36a619b9cec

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
import Theorems.hex_fd.hex_23.Thm_GlobalTheory_ConstituentsCompare_offBlock_iff
import Theorems.hex_e1.hex_a4.Thm_GlobalTheory_ConstituentsCompare_residualShape_iff
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_ConstituentsCompare_typeStanding_iff
import Theorems.hex_60.hex_da.Thm_GlobalTheory_ConstituentsCompare_constituents_iff
import Theorems.hex_65.hex_f9.Thm_GlobalTheory_ConstituentsCompare_shape_second_of_first
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_ConstituentsCompare_residualAbsIrr_of_first
import Theorems.hex_29.hex_8e.Thm_GlobalTheory_ConstituentsCompare_shape_first_of_second
import Theorems.hex_19.hex_7d.Thm_GlobalTheory_T_dense_frobenius_split_places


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
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution (hBN : BrauerNesbitt) (hC : GlobalTheory.TwSys.Cheb) (D : D7) :
    (IndefiniteRowSideFullHecke.SemisimplificationConstituents.TypeHypothesis D ↔ IndefiniteRowSideFullHecke.ResidualConstituentShape.TypePrimeSizes D) ∧
    (IndefiniteRowSideFullHecke.SemisimplificationConstituents.Constituents_at D ↔ CoeffTie D ∧ IndefiniteRowSideFullHecke.ResidualConstituentShape.Constituents_at D) ∧
    (∀ i (r : IndefiniteRowSideFullHecke.SemisimplificationConstituents.RepFam D i), GoodR D.nd i r → ∀ x ρ,
      (IndefiniteRowSideFullHecke.SemisimplificationConstituents.OffBlock D i (r x) ρ ↔ IndefiniteRowSideFullHecke.ResidualConstituentShape.IsBlockComplement D.nd i (r x) ρ)) ∧
    (∀ i r ρ, IndefiniteRowSideFullHecke.ResidualConstituentShape.ResidualShape D.nd i r ρ ↔
      IndefiniteRowSideFullHecke.SemisimplificationConstituents.ResidualShape D i r ρ ∧ AbsIrrSub (redRep D.nd i ρ) ⊤) ∧
    (LiftPointGood D → CoeffTie D ∧ IndefiniteRowSideFullHecke.ResidualConstituentShape.ConstituentsAndShape_at D →
      IndefiniteRowSideFullHecke.SemisimplificationConstituents.ConstituentsAndShape_at D ∧ ResidualAbsIrr D) ∧
    (GoodPointLift D → IndefiniteRowSideFullHecke.SemisimplificationConstituents.ConstituentsAndShape_at D ∧ ResidualAbsIrr D →
      CoeffTie D ∧ IndefiniteRowSideFullHecke.ResidualConstituentShape.ConstituentsAndShape_at D) := by
  have hc := constituents_iff hBN D (fun i => GlobalTheory.T.dense_frobenius_split_places hC D.nd i)
  refine ⟨typeStanding_iff D, hc, fun i r hr x ρ => offBlock_iff (hr x).1 ρ,
    fun i r ρ => residualShape_iff hBN r ρ, ?_, ?_⟩
  · rintro hg ⟨hO, h1, h2⟩
    exact ⟨⟨hc.2 ⟨hO, h1⟩, shape_second_of_first hBN D hO hg h2⟩, residualAbsIrr_of_first D hO h2⟩
  · rintro hg ⟨⟨h1, h2⟩, ha⟩
    exact ⟨(hc.1 h1).1, (hc.1 h1).2, shape_first_of_second hBN D hg h2 ha⟩
end GlobalTheory.ConstituentsCompare
