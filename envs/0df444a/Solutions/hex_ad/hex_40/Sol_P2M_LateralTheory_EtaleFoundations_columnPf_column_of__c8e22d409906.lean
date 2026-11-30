-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_columnPf_column_of__c8e22d409906
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:02:04.620315+00:00
-- url     : https://prove2.me/submissions/c4f18ced-bbe0-45f7-863f-4bb47af2995c

import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf
import Definitions.hex_0f.hex_bd.Def_Development_EtaleCohomology_TateTwists_MapMapEq
import Theorems.hex_7a.hex_73.Thm_LateralTheory_EtaleFoundations_columnPf_lift_of
import Theorems.hex_21.hex_fe.Thm_LateralTheory_EtaleFoundations_acyc_column_of_cut
import Theorems.hex_ba.hex_ac.Thm_LateralTheory_EtaleFoundations_columnPf_kill_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory.EtaleFoundations.columnPf
namespace LateralTheory.EtaleFoundations.columnPf
theorem _root_.solution (hK : kerLoc) : LateralTheory.EtaleFoundations.acyc.column :=
  LateralTheory.EtaleFoundations.acyc.column_of_cut (lift_of hK) kill_of
end LateralTheory.EtaleFoundations.columnPf
