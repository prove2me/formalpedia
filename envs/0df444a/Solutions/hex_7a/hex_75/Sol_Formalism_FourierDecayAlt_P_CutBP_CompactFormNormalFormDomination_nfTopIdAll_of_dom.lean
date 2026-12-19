-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopIdAll_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:50:01.237419+00:00
-- url     : https://prove2.me/submissions/16c8f5b8-5018-48a2-aef4-d6a169154801

import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
import Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
import Definitions.hex_72.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFJCutFF
import Definitions.hex_10.hex_6b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFHatProdKBS
import Definitions.hex_a5.hex_06.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalC
import Theorems.hex_09.hex_69.Thm_CompanionTheory_BpCpt_NFId_nfTopIdAll_of_diag
import Theorems.hex_ec.hex_6d.Thm_CompanionTheory_NFCpt_top_form_all_compact
import Theorems.hex_80.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_top_pointwise_all_levels_holds
import Theorems.hex_d8.hex_11.Thm_Formalism_FourierDecayAlt_P_CutSE_actual_compact_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
theorem _root_.solution (h3 : NFTopDomAll) : NFTopIdAll :=
  CompanionTheory.BpCpt.NFId.nfTopIdAll_of_diag (CompanionTheory.NFCpt.top_form_all_compact CutSE.actual_compact_theorem)
    top_pointwise_all_levels_holds h3
end Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
