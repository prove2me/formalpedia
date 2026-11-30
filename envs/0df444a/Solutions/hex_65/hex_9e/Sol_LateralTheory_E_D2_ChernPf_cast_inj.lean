-- Prove2me | solution 1 for LateralTheory.E.D2.ChernPf.cast_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:17.666172+00:00
-- url     : https://prove2.me/submissions/cdeea22d-c829-499b-b64f-6a3ccff9bd2c

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.ChernPf
variable {q : ℕ} {E : Spc} {N : ℕ}
namespace LateralTheory.E.D2.ChernPf
theorem _root_.solution {n i n' i' : ℤ} {x y : Ht q E n i} (h1 : n = n') (h2 : i = i') (e : x.cast h1 h2 = y.cast h1 h2) : x = y := by
  subst h1 h2; exact e
end LateralTheory.E.D2.ChernPf
