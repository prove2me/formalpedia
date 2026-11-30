-- Prove2me | solution 1 for LateralTheory.E.AICAcycPf.AICAcyc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:15.520246+00:00
-- url     : https://prove2.me/submissions/b099ba8d-44d8-45b2-bc5c-a746fb708c70

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
import Theorems.hex_4d.hex_2b.Thm_LateralTheory_E_AICAcycPf_acyc_of_iso
import Theorems.hex_7e.hex_7d.Thm_LateralTheory_E_AICAcycPf_aff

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
open LateralTheory LateralTheory.E LateralTheory.E.AICAcycPf
namespace LateralTheory.E.AICAcycPf
theorem _root_.solution (hZ : HZero) (hMV : MV) (hStep : Step) (hCov : Cov) : AICAcyc := by
  intro hyp q Z _ _ hZs hq
  refine hCov q (fun W => Acyc q (sch.obj W)) ?_ ?_ ?_ Z hZs hq
  · intro X Y e h
    exact acyc_of_iso q e h
  · intro W hA hW hWq
    exact aff hyp.b5 q W hW hWq
  · intro U V X f g _ _ hc hX hU hV hq' hPU hPV hPW
    exact hStep hyp hMV hZ q f g hc hX hU hV hq' hPU hPV hPW
end LateralTheory.E.AICAcycPf
