-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.exists_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:51.343302+00:00
-- url     : https://prove2.me/submissions/2469a494-33cd-47e4-935e-f0c01860aa2e

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam
import Theorems.hex_dd.hex_56.Thm_Formalism_MainNotions_RamifiedCoefficientChains_eBd_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η S b a : ℕ) (s₁ E e₂ : ℝ) (hb : b ≤ h)
    (ha : (a : ℝ) ≤ aR l (h + η) + 1)
    (hs₁ : s₁ ≤ (2 * (a : ℝ) + 2 * (η : ℝ) + (S : ℝ)) / ((l : ℝ) - 1) + 2 * lam l (h + η))
    (hE : E ≤ (3 * (a : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) + 3 * lam l (h + η))
    (he₂ : e₂ ≤ (b : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) + E + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η)
      + 2 * (S : ℝ) + 5 + lam l (h + η)) :
    ∃ e : ℕ, s₁ + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η + e₂ + (S : ℝ) + E + Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) ≤ e ∧
      (e : ℝ) ≤ eBd 32 4 10 25 l (h + η) S η := by
  have h1 := eBd_parts l hl h η S b a s₁ E e₂ 1 zero_le_one hb ha hs₁ hE he₂
  norm_num at h1
  set x := s₁ + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η + e₂ + (S : ℝ) + E + Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) with hx
  refine ⟨⌈x⌉₊, Nat.le_ceil x, ?_⟩
  rcases le_or_gt 0 x with h0 | h0
  · exact (Nat.ceil_lt_add_one h0).le.trans h1
  · rw [Nat.ceil_eq_zero.2 h0.le]
    have h2 := one_le_lam l (h + η) (by omega)
    have hl' : (11 : ℝ) ≤ l := by exact_mod_cast hl
    unfold eBd
    have t1 : 0 ≤ 32 * (((h + η : ℕ) : ℝ)) / (l : ℝ) ^ 2 := by positivity
    have t2 : 0 ≤ 10 * (η : ℝ) / ((l : ℝ) - 1) :=
      div_nonneg (by positivity) (by linarith)
    have t3 : 0 ≤ 4 * (S : ℝ) := by positivity
    push_cast at t1 ⊢
    linarith
end Formalism.MainNotions.RamifiedCoefficientChains
