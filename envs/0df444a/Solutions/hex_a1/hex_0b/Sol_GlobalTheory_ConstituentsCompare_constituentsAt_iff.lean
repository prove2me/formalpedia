-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.constituentsAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:12:08.623481+00:00
-- url     : https://prove2.me/submissions/68efd391-6cfe-4b45-9fad-06b1edb03582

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
import Theorems.hex_db.hex_c0.Thm_GlobalTheory_ConstituentsCompare_residualSame_of_common
import Theorems.hex_87.hex_04.Thm_GlobalTheory_ConstituentsCompare_residualCommon_iff
import Theorems.hex_62.hex_10.Thm_GlobalTheory_ConstituentsCompare_coeffLarge_of
import Theorems.hex_dc.hex_b3.Thm_GlobalTheory_ConstituentsCompare_enlargement_of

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
    IndefiniteRowSideFullHecke.SemisimplificationConstituents.ConstituentsAt D i ↔
      IndefiniteRowSideFullHecke.ResidualConstituentShape.CoeffLarge D.nd i ∧ (IndefiniteRowSideFullHecke.ResidualConstituentShape.EnlargementAt D.nd D.naut i ∧
        (IndefiniteRowSideFullHecke.ResidualConstituentShape.CoeffLarge D.nd i → ∀ r, GoodR D.nd i r → IndefiniteRowSideFullHecke.ResidualConstituentShape.ConstituentsOver D.nd i r)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hover : ∀ r, GoodR D.nd i r → IndefiniteRowSideFullHecke.ResidualConstituentShape.ConstituentsOver D.nd i r := fun r hr =>
      ⟨fun x => ⟨(hr x).2.1, h2 r hr x⟩, residualSame_of_common h3 r hr⟩
    refine ⟨coeffLarge_of h1 h2, ?_, fun _ => hover⟩
    obtain ⟨r, hr⟩ := h1
    exact enlargement_of hBN hd r hr (hover r hr)
  · rintro ⟨hO, -, h⟩
    have h := h hO
    obtain ⟨r, hr, -⟩ := hO
    exact ⟨⟨r, hr⟩, fun r hr x => ((h r hr).1 x).2,
      (residualCommon_iff hBN hd).2 fun r hr => (h r hr).2⟩
end GlobalTheory.ConstituentsCompare
