-- Prove2me | solution 1 for UpperTheory.V.KH.Chain.face_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:33:45.866917+00:00
-- url     : https://prove2.me/submissions/ea5a90a9-62c1-49be-8bcc-59f3c6fd20d3

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
namespace Chain
theorem _root_.solution {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] (p : ℕ) (i : Fin (p + 2)) (g : G)
    (c : Chain P (p + 1)) : Chain.face P p i (g • c) = g • Chain.face P p i c := rfl
end Chain
end UpperTheory.V.KH
