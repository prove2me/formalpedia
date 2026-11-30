-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.ev_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:46:35.462272+00:00
-- url     : https://prove2.me/submissions/78555234-eeb3-4c0b-8d39-7775469a9b2c

import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
import Definitions.hex_bd.hex_e4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafUnivSumPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {P Q R : PSh} (f : P ⟶ R) (g : Q ⟶ R) (U : AlgebraicGeometry.Scheme.{0}ᵒᵖ) :
    IsPullback ((pullback.fst f g).app U) ((pullback.snd f g).app U) (f.app U) (g.app U) :=
  (IsPullback.of_hasPullback f g).map ((evaluation _ _).obj U)
end LateralTheory.CohomologicalPurity.TubeCut
