-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafExcFormal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:22.382584+00:00
-- url     : https://prove2.me/submissions/5b321b34-f46f-4ae3-9dd1-51e8f6e164cd

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Theorems.hex_5b.hex_f9.Thm_LateralTheory_CohomologicalPurity_LeafExcCx_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hI : LeafExcIdent) (hD : LeafExcDeg) : LeafExcFormal := by
  intro q P' P φ h
  exact LeafExcCx_of hI q φ (hD q φ h)
end LateralTheory.CohomologicalPurity
