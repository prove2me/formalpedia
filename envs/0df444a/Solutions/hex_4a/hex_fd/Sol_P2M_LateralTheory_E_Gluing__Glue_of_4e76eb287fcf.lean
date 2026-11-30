-- Prove2me | solution 1 for P2M_LateralTheory_E_Gluing__Glue_of_4e76eb287fcf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:21.216842+00:00
-- url     : https://prove2.me/submissions/d3cb6a10-12e0-43cf-ba7c-9e90b1df1400

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_e4.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_GlueOf
import Theorems.hex_cd.hex_d7.Thm_P2M_LateralTheory_E_Gluing__glue_bb8394caf53b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.Gluing₂
namespace LateralTheory.E.Gluing₂
theorem _root_.solution (_hL : LateralTheory.E.t_E1Cut.EtLift) (_hA : LateralTheory.E.t_E1Cut.EtAIC) : LateralTheory.E.FinEtSectionPf.Glue := glue
end LateralTheory.E.Gluing₂
