-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numerical_bound_second_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:52.593677+00:00
-- url     : https://prove2.me/submissions/2349cd7a-8c45-4f4f-92e0-978c7342411d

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
theorem _root_.solution (Cs' Cl m k n : ℝ) (hm8 : 8 ≤ m) (hmk : m ≤ k) (hs' : |Cs'| ≤ m) (hCl : 8 ≤ Cl)
    (hn0 : 0 ≤ n) : Cs' * k * m ^ 3 ≤ Cl * k * m ^ 4 + n * m ^ 10 := by
  have hCs' : Cs' ≤ |Cs'| := le_abs_self _
  have hn0' : 0 ≤ n * m ^ 10 := by positivity
  have h1 : Cs' * k * m ^ 3 ≤ m * k * m ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity)
  have h2 : m * k * m ^ 3 = 1 * k * m ^ 4 := by ring
  have h3 : 1 * k * m ^ 4 ≤ Cl * k * m ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity)
  linarith
end Formalism.MainNotions.BridgeLemma
