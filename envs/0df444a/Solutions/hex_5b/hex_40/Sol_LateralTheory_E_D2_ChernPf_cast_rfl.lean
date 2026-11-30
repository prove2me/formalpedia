-- Prove2me | solution 1 for LateralTheory.E.D2.ChernPf.cast_rfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:11.312165+00:00
-- url     : https://prove2.me/submissions/769379ab-b475-4a1e-a371-65e9863bff3a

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
namespace LateralTheory.E.D2.ChernPf
theorem _root_.solution {q : ℕ} {E : Spc} {n i : ℤ} (x : Ht q E n i) (h1 : n = n) (h2 : i = i) : x.cast h1 h2 = x := rfl
end LateralTheory.E.D2.ChernPf
