-- Prove2me | solution 1 for GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:03:01.136481+00:00
-- url     : https://prove2.me/submissions/06660d0d-43a8-40fb-81c2-bf3ffaf5c908

import Mathlib
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationBoundTypePrimePlaceOfChainAgreemeStatement
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreement
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_40.hex_53.Thm_GlobalTheory_T_periodValuationBound_typePrimePlace_of_chainAgreement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc GlobalTheory.Mem.Top GlobalTheory.AtG
open GlobalTheory GlobalTheory.AtG
namespace GlobalTheory.AtG
theorem _root_.solution : JetSplitAmb → ∀ (D : D7) (L : SizeData₂ D) (EX : ErrX D) (Dx : DivX D),
    (∀ μ, (μ = D.what₂.mu0 ∨ ∃ w, μ = D.what₂.muAt w) → TiesAt D EX Dx μ) → (∀ i, GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.SizeAt D i) →
    Formalism.L2.G.Adm2InU.UsedTuplesBoundByConstant D L EX 1 := by
  intro hJ D L EX Dx hT hS i w hw u hu μ hμ
  exact GlobalTheory.T.periodValuationBound_typePrimePlace_of_chainAgreement hJ D L EX Dx μ (hT μ hμ) i (hS i) w hw u hu
end GlobalTheory.AtG
