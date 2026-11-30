-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_num_bv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:35:35.864794+00:00
-- url     : https://prove2.me/submissions/020602cf-a658-4f24-b874-9c556d0012f2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cs m k n : ℝ) (hm8 : 8 ≤ m) (hmk : m ≤ k) (hs : 128 * |Cs| ≤ m) (hn0 : 0 ≤ n)
    (hn2k : n ≤ 2 * k) : Cs * n ^ 7 ≤ k ^ 8 := by
  have hCs0 := abs_nonneg Cs
  have hCs : Cs ≤ |Cs| := le_abs_self _
  have hk0 : 0 ≤ k := by linarith
  have h1 : n ^ 7 ≤ (2 * k) ^ 7 := pow_le_pow_left₀ hn0 hn2k 7
  have h2 : Cs * n ^ 7 ≤ |Cs| * (2 * k) ^ 7 :=
    le_trans (mul_le_mul_of_nonneg_right hCs (by positivity)) (mul_le_mul_of_nonneg_left h1 hCs0)
  have h3 : |Cs| * (2 * k) ^ 7 = 128 * |Cs| * k ^ 7 := by ring
  have h4 : 128 * |Cs| * k ^ 7 ≤ k * k ^ 7 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : k * k ^ 7 = k ^ 8 := by ring
  linarith
end Formalism.MainNotions.BridgeLemma
