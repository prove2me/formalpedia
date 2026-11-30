-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.smap_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:56.175645+00:00
-- url     : https://prove2.me/submissions/83be7d39-e8e3-41b7-9371-bea45bf71bcb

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
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {R : Type} [CommRing R] {G G' : Shv R} (g : G ⟶ G') {X : Scheme.{0}} (a b : Sec G X) :
    Sec.map g (a - b) = Sec.map g a - Sec.map g b := map_sub (g.hom.app (op X)).hom a b
end LateralTheory.CohomologicalPurity.DictPf
