-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwSecLocPf.TwSecLoc_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:27:18.04268+00:00
-- url     : https://prove2.me/submissions/0cb67128-f29a-4a54-a9a3-fe1ed6528e7f

import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
import Definitions.hex_7d.hex_30.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfZarR
import Theorems.hex_be.hex_da.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_ZarPow_of
import Theorems.hex_33.hex_23.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_TwSecLoc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf
namespace LateralTheory.EtaleFoundations.TwSecLocPf
theorem _root_.solution (hA : AlgPow) : LateralTheory.EtaleFoundations.TwLocPf.TwSecLoc := TwSecLoc_of (ZarPow_of hA)
end LateralTheory.EtaleFoundations.TwSecLocPf
