-- Prove2me | solution 1 for LateralTheory.E.KillCokPf.Glue.ProdGlue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:09:19.169632+00:00
-- url     : https://prove2.me/submissions/c3715ed5-8a02-45dd-8aa1-67a0dbacff4e

import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Theorems.hex_e4.hex_9b.Thm_LateralTheory_E_KillCokPf_Glue_et_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Glue
namespace LateralTheory.E.KillCokPf.Glue
theorem _root_.solution (hP : PushGlue) : ProdGlue := by
  intro hC q _ i D Y' φ' m y ι _ D₁ e he hk
  exact ⟨et_pi D₁ e he, hP hC q i φ' m y D₁ e he hk⟩
end LateralTheory.E.KillCokPf.Glue
