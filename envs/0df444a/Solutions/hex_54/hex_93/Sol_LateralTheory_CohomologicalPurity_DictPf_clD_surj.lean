-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.clD_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:45:40.32314+00:00
-- url     : https://prove2.me/submissions/099cb3b8-3b18-4f26-b3e0-de79f33ba8ec

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution (P : PSh) (x : CohomologyClass ((chains (ZMod q)).obj (disc.obj P)) (KK q i) n) :
    ∃ a, a ≫ (KK q i).d n (n + 1) = 0 ∧ clD hD q n i P a = x :=
  (hD (ZMod q) (KK q i) n).choose_spec.2.1 P x
end LateralTheory.CohomologicalPurity.DictPf
