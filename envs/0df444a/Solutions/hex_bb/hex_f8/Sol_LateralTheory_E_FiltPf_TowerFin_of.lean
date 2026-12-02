-- Prove2me | solution 1 for LateralTheory.E.FiltPf.TowerFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:09:12.221715+00:00
-- url     : https://prove2.me/submissions/3540b93b-df3b-4d81-824e-af2d4291d8bb

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
import Theorems.hex_a6.hex_12.Thm_LateralTheory_E_TowerFinPf_claim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
namespace LateralTheory.E.FiltPf
theorem _root_.solution : LateralTheory.E.FiltPf.TowerFin := by
  intro R _ F K L f n P hz hp
  exact LateralTheory.E.TowerFinPf.claim R F n (P + 1) f (fun i hi => hz i (by push_cast at hi; omega)) hp
end LateralTheory.E.FiltPf
