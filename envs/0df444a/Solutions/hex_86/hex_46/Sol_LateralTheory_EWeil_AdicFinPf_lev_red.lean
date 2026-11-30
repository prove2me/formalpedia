-- Prove2me | solution 1 for LateralTheory.EWeil.AdicFinPf.lev_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:13.069531+00:00
-- url     : https://prove2.me/submissions/7dc6dcaf-4d85-4a37-a473-14ee00c6f54c

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)
namespace LateralTheory.EWeil.AdicFinPf
theorem _root_.solution (k : ℕ) (x : Hl l E n i) :
    red (l ^ (k + 1)) (l ^ k) E n i (LateralTheory.KummerTheory.lev l x (k + 1)) = LateralTheory.KummerTheory.lev l x k := x.2 k
end LateralTheory.EWeil.AdicFinPf
