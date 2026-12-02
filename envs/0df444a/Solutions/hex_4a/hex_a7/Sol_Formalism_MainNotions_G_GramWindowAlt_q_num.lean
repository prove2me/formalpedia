-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.q_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:38.909773+00:00
-- url     : https://prove2.me/submissions/fea61b91-63b5-4676-b620-81db96aa29e8

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (J W a k Y b' p : ℝ) (hY : 1 ≤ Y) (hk : 5 ≤ k) (hb : 0 < b') (hpk : k ^ 2 * Y ^ 2 ≤ p) (hpb : p * b' < a)
    (hJ : J ≤ 5 / 2 * b') (hW : a / (k * Y) ≤ W) : 0 < W ∧ J / W ≤ 1 / (2 * Y) := by
  have hY0 : 0 < Y := by linarith
  have hk0 : 0 < k := by linarith
  have hkY : 0 < k * Y := mul_pos hk0 hY0
  have hp0 : 0 < p := by
    have : 0 < k ^ 2 * Y ^ 2 := by positivity
    linarith
  have ha0 : 0 < a := by
    have := mul_pos hp0 hb
    linarith
  have hW1 : k * Y * b' < a / (k * Y) := by
    rw [lt_div_iff₀ hkY]
    have e : k * Y * b' * (k * Y) = k ^ 2 * Y ^ 2 * b' := by ring
    rw [e]
    have : k ^ 2 * Y ^ 2 * b' ≤ p * b' := mul_le_mul_of_nonneg_right hpk hb.le
    linarith
  have hkYb : 0 < k * Y * b' := by positivity
  have hW0 : 0 < W := by linarith
  refine ⟨hW0, ?_⟩
  rw [div_le_div_iff₀ hW0 (by positivity)]
  have h1 : J * (2 * Y) ≤ 5 * b' * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hJ (by linarith : (0 : ℝ) ≤ 2 * Y)]
  have h2 : 5 * b' * Y ≤ k * Y * b' := by
    nlinarith [mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ Y * b')]
  linarith
end Formalism.MainNotions.G.GramWindowAlt
