-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.ev_cofan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:46:32.733894+00:00
-- url     : https://prove2.me/submissions/d902c374-c11f-4a67-beb9-c669f3a08d60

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
theorem _root_.solution {A : Type} {X : A → PSh} (c : Cofan X) (hc : IsColimit c) (U : AlgebraicGeometry.Scheme.{0}ᵒᵖ) :
    Nonempty (IsColimit (Cofan.mk (c.pt.obj U) fun a => (c.inj a).app U)) :=
  ⟨(isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj U) X c.inj).1
    (isColimitOfPreserves ((evaluation _ _).obj U) hc)⟩
end LateralTheory.CohomologicalPurity.TubeCut
