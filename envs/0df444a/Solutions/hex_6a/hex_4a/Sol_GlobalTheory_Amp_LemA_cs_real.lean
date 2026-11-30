-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.cs_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:59:33.630316+00:00
-- url     : https://prove2.me/submissions/f854fa13-5a02-49c8-a477-c7a68b02ef3a

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution (A B : ℝ) (c : ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ s : ℝ, 0 ≤ A ^ 2 + 2 * s * ‖c‖ ^ 2 + s ^ 2 * ‖c‖ ^ 2 * B ^ 2) : ‖c‖ ≤ A * B := by
  have hd : discrim (‖c‖ ^ 2 * B ^ 2) (2 * ‖c‖ ^ 2) (A ^ 2) ≤ 0 :=
    discrim_le_zero fun s => by have := h s; nlinarith
  unfold discrim at hd
  rcases (norm_nonneg c).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h2 : 0 < ‖c‖ ^ 2 := by positivity
    have h3 : ‖c‖ ^ 2 ≤ (A * B) ^ 2 := by
      by_contra hh
      push Not at hh
      nlinarith
    exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
end GlobalTheory.Amp.LemA
