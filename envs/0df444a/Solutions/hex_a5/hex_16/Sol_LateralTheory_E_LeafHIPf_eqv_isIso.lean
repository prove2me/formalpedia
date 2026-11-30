-- Prove2me | solution 1 for LateralTheory.E.LeafHIPf.eqv_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:22.477321+00:00
-- url     : https://prove2.me/submissions/3df62cf8-2f3a-4738-b139-a3a245bf392d

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
import Theorems.hex_66.hex_06.Thm_LateralTheory_E_LeafHIPf_eqv_iso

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf
namespace LateralTheory.E.LeafHIPf
theorem _root_.solution {R : Type} [CommRing R] {X Y : Scheme.{0}} (a : X ⟶ Y) [IsIso a] (F : Shv R) :
    Eqv R (sch.map a) F :=
  eqv_iso (sch.mapIso (asIso a)) F
end LateralTheory.E.LeafHIPf
