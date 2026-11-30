-- Prove2me | solution 1 for UpperTheory.Win.fm_div_min_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:37:02.811979+00:00
-- url     : https://prove2.me/submissions/e697ec27-8cba-4bd3-b3d9-1fcda20f08dd

import Mathlib
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadRowsShareBoundTwoPrimesStatement
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Theorems.hex_3d.hex_5c.Thm_UpperTheory_Win_two_mul_div_le_exp
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.Win
namespace UpperTheory.Win
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hP : ParameterChoice' D L) (h : SizesAt L) (hx : Real.exp 209 ≤ L.sc.x) :
    2 * ((D.R.f : ℝ) * D.R.m) / ((min D.host.q D.host.d : ℕ) : ℝ) ≤ Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) := by
  obtain ⟨-, -, hK, -, hT, -, hQ, -⟩ := h
  have hx1 := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have he0 := L.sc.eps_pos
  have he1 := L.sc.eps_lt
  have h1 := D.R.m_add_three_le_k
  have h2 := D.R.rank_add_five_le
  have h3 : D.R.f ≤ D.R.k := D.R.f_le_k
  have sq : ∀ (y : ℕ) (a b : ℝ), D.R.k ≤ y → (y : ℝ) ≤ L.sc.x ^ a → a + a ≤ b → (D.R.f : ℝ) * D.R.m ≤ L.sc.x ^ b := by
    intro y a b hy ha hb
    have a1 : (D.R.f : ℝ) ≤ y := by exact_mod_cast h3.trans hy
    have a2 : (D.R.m : ℝ) ≤ y := by exact_mod_cast (by omega : D.R.m ≤ y)
    calc (D.R.f : ℝ) * D.R.m ≤ L.sc.x ^ a * L.sc.x ^ a :=
          mul_le_mul (a1.trans ha) (a2.trans ha) (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx0 _).le
      _ = L.sc.x ^ (a + a) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le hb
  refine two_mul_div_le_exp (c := 2 * L.Ct) hx L.sc.ez_pos
    (sq D.R.t _ _ (by omega) hT.2 (by unfold szTh; linarith))
    (sq D.R.k _ _ le_rfl hK.2 (by unfold szTh; linarith)) ?_ ?_
  · rw [Nat.cast_min]
    exact lt_min hP.qd_pow.1 hP.qd_pow.2
  · rcases min_choice D.host.q D.host.d with e | e <;> rw [e]
    · exact hQ.2.1
    · exact hQ.2.2.2.1
end UpperTheory.Win
