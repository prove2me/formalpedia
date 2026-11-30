-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.Sep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:11.143398+00:00
-- url     : https://prove2.me/submissions/3275c0a3-cc0d-4787-8bcf-af85a05e8c4e

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Theorems.hex_02.hex_59.Thm_LateralTheory_E_AugBijPf_res_comp
import Theorems.hex_52.hex_7d.Thm_LateralTheory_E_AugBijPf_sheafFor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution : Sep := by
  intro R _ F T ι V g he hs x y hxy
  have h := (Presieve.isSheafFor_arrows_iff_pullbacks _ _).1 (sheafFor F g he hs) (fun i => Sec.res (g i) y) (by
    intro i j
    change Sec.res _ (Sec.res _ y) = Sec.res _ (Sec.res _ y)
    rw [res_comp, res_comp, pullback.condition])
  exact h.unique (fun i => hxy i) (fun i => rfl)
end LateralTheory.E.AugBijPf
