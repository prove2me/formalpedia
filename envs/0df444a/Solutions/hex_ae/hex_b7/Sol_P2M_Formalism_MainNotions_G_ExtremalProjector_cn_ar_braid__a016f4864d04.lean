-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_ExtremalProjector_cn_ar_braid__a016f4864d04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:51.865159+00:00
-- url     : https://prove2.me/submissions/cc03d24c-6fc0-47c1-a9b9-edb16f750ac4

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
set_option maxHeartbeats 3200000
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {p P Q R P' Q' R' x y z a b c : ℕ} (hxy : x < y) (hyz : y < z) (hab : a < b) (hbc : b < c)
    (o : (P < Q ∧ Q < R) ∨ (R < Q ∧ Q < P))
    (p1 : (x = b ∧ y = c ∧ P = p ∧ P' = p + 2) ∨ (x = a ∧ y = c ∧ P = p + 1 ∧ P' = p + 1) ∨
      (x = a ∧ y = b ∧ P = p + 2 ∧ P' = p) ∨
      (¬ (x = b ∧ y = c) ∧ ¬ (x = a ∧ y = c) ∧ ¬ (x = a ∧ y = b) ∧ P' = P ∧ (P < p ∨ p + 3 ≤ P)))
    (p2 : (x = b ∧ z = c ∧ Q = p ∧ Q' = p + 2) ∨ (x = a ∧ z = c ∧ Q = p + 1 ∧ Q' = p + 1) ∨
      (x = a ∧ z = b ∧ Q = p + 2 ∧ Q' = p) ∨
      (¬ (x = b ∧ z = c) ∧ ¬ (x = a ∧ z = c) ∧ ¬ (x = a ∧ z = b) ∧ Q' = Q ∧ (Q < p ∨ p + 3 ≤ Q)))
    (p3 : (y = b ∧ z = c ∧ R = p ∧ R' = p + 2) ∨ (y = a ∧ z = c ∧ R = p + 1 ∧ R' = p + 1) ∨
      (y = a ∧ z = b ∧ R = p + 2 ∧ R' = p) ∨
      (¬ (y = b ∧ z = c) ∧ ¬ (y = a ∧ z = c) ∧ ¬ (y = a ∧ z = b) ∧ R' = R ∧ (R < p ∨ p + 3 ≤ R))) :
    (P' < Q' ∧ Q' < R') ∨ (R' < Q' ∧ Q' < P') := by
  rcases p1 with h1' | h1' | h1' | h1' <;> rcases p2 with h2' | h2' | h2' | h2' <;>
    rcases p3 with h3' | h3' | h3' | h3' <;> rcases o with o | o <;> omega
end Formalism.MainNotions.G.ExtremalProjector
