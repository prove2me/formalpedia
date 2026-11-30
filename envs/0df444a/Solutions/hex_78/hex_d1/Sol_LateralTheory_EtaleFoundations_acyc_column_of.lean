-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.acyc.column_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:31.946716+00:00
-- url     : https://prove2.me/submissions/24c1ae71-6882-479b-b309-30345d7ddd7f

import Definitions.hex_0f.hex_bd.Def_Development_EtaleCohomology_TateTwists_MapMapEq
import Definitions.hex_1d.hex_6f.Def_Development_EtaleCohomology_TateTwists_ColumnOf
import Theorems.hex_4a.hex_d4.Thm_LateralTheory_EtaleFoundations_columnPf_kerLoc_of
import Theorems.hex_ad.hex_40.Thm_P2M_LateralTheory_EtaleFoundations_columnPf_column_of__c8e22d409906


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
namespace LateralTheory.EtaleFoundations.acyc
theorem _root_.solution : LateralTheory.EtaleFoundations.acyc.column := column_of' kerLoc_of
end LateralTheory.EtaleFoundations.acyc
