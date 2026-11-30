-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.Pj.incl_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:29:03.587728+00:00
-- url     : https://prove2.me/submissions/693e7d95-a39d-471e-b15a-0ccf379a9c06

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_97.hex_af.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCutDef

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
namespace Pj
theorem _root_.solution (N : ℕ) : Pj.incl N ≫ Pj.line N 0 = Pj.line N 1 := rfl
end Pj
end LateralTheory.CohomologicalPurity.Thom
