-- Prove2me | solution 1 for LateralTheory.E.Deg0Pf.prim_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:05.612214+00:00
-- url     : https://prove2.me/submissions/02a1dd98-0b5a-4817-80c7-fc6a3a13950b

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_82.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_PrimMapComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.Deg0Pf
namespace LateralTheory.E.Deg0Pf
theorem _root_.solution {q : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (ζ : Prim q A) : (ζ.map f).map g = ζ.map (g.comp f) := rfl
end LateralTheory.E.Deg0Pf
