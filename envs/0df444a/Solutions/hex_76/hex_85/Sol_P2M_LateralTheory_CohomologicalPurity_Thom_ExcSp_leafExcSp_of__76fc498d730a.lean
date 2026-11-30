-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafExcSp_of__76fc498d730a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:58.63778+00:00
-- url     : https://prove2.me/submissions/80a6b2a8-220e-4b4b-9ef1-df1d84aba43e

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7f.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPf
import Theorems.hex_f7.hex_9b.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafExcSp_of
import Theorems.hex_68.hex_bd.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeQI_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (hM : LeafChainsMono) (hK : LeafCokIso) (hC : LeafConeCok) (hR : LeafHsRel) : LeafExcSp :=
  leafExcSp_of (leafConeQI_of hM hK hC) hR
end LateralTheory.CohomologicalPurity.Thom.ExcSp
