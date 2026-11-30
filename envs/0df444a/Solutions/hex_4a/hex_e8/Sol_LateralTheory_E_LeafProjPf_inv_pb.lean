-- Prove2me | solution 1 for LateralTheory.E.LeafProjPf.inv_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:22.674663+00:00
-- url     : https://prove2.me/submissions/dd0a09c2-9e98-42dd-998b-d1bbf7aeb9a4

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf
namespace LateralTheory.E.LeafProjPf
theorem _root_.solution (q : ℕ) {E : Spc} {P : Spc} (g : P ⟶ E) (hE : Inv q E) : Inv q P :=
  fun U ⟨x⟩ => hE U ⟨LateralTheory.E.t_E6Cut.sxMap g x⟩
end LateralTheory.E.LeafProjPf
