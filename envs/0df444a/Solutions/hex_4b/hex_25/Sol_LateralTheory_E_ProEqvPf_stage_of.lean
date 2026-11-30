-- Prove2me | solution 1 for LateralTheory.E.ProEqvPf.stage_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:46.186294+00:00
-- url     : https://prove2.me/submissions/8ce93882-4e5c-4b68-b96f-d743fd40ff47

import Definitions.hex_18.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPf
import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Theorems.hex_06.hex_17.Thm_LateralTheory_E_ProEqvPf_stageA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.ProEqvPf
namespace LateralTheory.E.ProEqvPf
theorem _root_.solution (hB : StageB) : PiLocalization₂ := by
  intro hC H q i A _ _ hq Y _ _ g y J _ _ D c ι hc hp n
  exact ⟨fun x hx => stageA hC H q i A hq g y D c ι hc hp n x hx, hB hC H q i A hq g y D c ι hc hp n⟩
end LateralTheory.E.ProEqvPf
