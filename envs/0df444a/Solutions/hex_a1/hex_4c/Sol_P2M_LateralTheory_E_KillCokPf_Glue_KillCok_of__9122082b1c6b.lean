-- Prove2me | solution 1 for P2M_LateralTheory_E_KillCokPf_Glue_KillCok_of__9122082b1c6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:13:57.579361+00:00
-- url     : https://prove2.me/submissions/86283794-607e-4fc7-9b37-6968704160b4

import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Theorems.hex_44.hex_37.Thm_LateralTheory_E_KillCokPf_Glue_ProdGlue_of
import Theorems.hex_1c.hex_c2.Thm_LateralTheory_E_KillCokPf_Asm_Assemble_of
import Theorems.hex_cb.hex_7d.Thm_LateralTheory_E_KillCokPf_KillCok_of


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
theorem _root_.solution (hC : Coprod) (hP : LateralTheory.E.KillCokPf.Pointwise) (hG : PushGlue) : LateralTheory.E.DescLocPf.Fine.KillCok :=
  LateralTheory.E.KillCokPf.KillCok_of hC hP (Assemble_of (ProdGlue_of hG))
end LateralTheory.E.KillCokPf.Glue
