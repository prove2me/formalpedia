-- Prove2me | solution 1 for LateralTheory.E.ContPf.Cont_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:59.516139+00:00
-- url     : https://prove2.me/submissions/48515f49-33cc-487c-81d5-1a474c7196e4

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ContPf
namespace LateralTheory.E.ContPf
theorem _root_.solution (hMV : MV) (hA : ContAff) (hS : ContStep) (hI : ContInd) : Cont := by
  intro h q J _ _ D c hc ha hcs hqs hu n i
  obtain ⟨j0⟩ := IsCofiltered.nonempty (C := J)
  have := hcs j0
  have := hqs j0
  have key : PC (D.obj j0) := hI PC (fun X _ => hA h X) (fun X U V hU hV hUV pU pV pW => hS h hMV X U V hU hV hUV pU pV pW)
    (D.obj j0)
  exact key q D c hc ha hcs hqs hu j0 ⟨Iso.refl _⟩ n i
end LateralTheory.E.ContPf
