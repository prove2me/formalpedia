-- Prove2me | solution 1 for LateralTheory.E.ProEqvPf.ProEqv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:38.25541+00:00
-- url     : https://prove2.me/submissions/63613506-ddd3-4adb-9d2c-3373d5d64d3e

import Definitions.hex_38.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_CoverCut
import Definitions.hex_18.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut
open LateralTheory LateralTheory.E LateralTheory.E.ProEqvPf
namespace LateralTheory.E.ProEqvPf
theorem _root_.solution (hC : Cont) (hM : MV) (hS : PiLocalization₂) (hG : Glue) : ProEqv := by
  intro H q i A _ _ hq Y _ _ g hY n
  refine hG hM H q i A hq g n (fun x hx y => ?_) (fun z y => ?_)
  · obtain ⟨J, _, _, D, c, ι, hc, hp⟩ := hY y
    obtain ⟨j, hj⟩ := (hS hC H q i A hq g y D c ι hc hp n).1 x hx
    exact ⟨_, ι j, (hc.2.1 j).1, (hc.2.1 j).2.1, (hc.2.1 j).2.2, hj⟩
  · obtain ⟨J, _, _, D, c, ι, hc, hp⟩ := hY y
    obtain ⟨j, hj⟩ := (hS hC H q i A hq g y D c ι hc hp n).2 z
    exact ⟨_, ι j, (hc.2.1 j).1, (hc.2.1 j).2.1, (hc.2.1 j).2.2, hj⟩
end LateralTheory.E.ProEqvPf
