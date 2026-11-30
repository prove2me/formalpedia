-- Prove2me | solution 1 for N4Code.alpha_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:08:47.47869+00:00
-- url     : https://prove2.me/submissions/e4763a3c-8e11-44f6-83a5-be8207032441

import Definitions.hex_4e.hex_41.Def_N4Code_Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Theorems.hex_6a.hex_69.Thm_N4Code_wordTransform_inv_left
import Theorems.hex_85.hex_bf.Thm_N4Code_wordTransform_bijective
import Theorems.hex_50.hex_30.Thm_N4Code_dCode_equiv

set_option autoImplicit true
open scoped BigOperators
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (h : Equivalent C C') (d : ℕ) :
    alpha C' d = alpha C d := by
  rcases h with ⟨ρ, p, f, h⟩
  have hd : ∀ y : Word n, dCode C' y = dCode C (wordTransform p f y) := dCode_equiv C C' h
  unfold alpha
  calc
    (∑ y : Word n, if dCode C' y = d then 1 else 0)
        = ∑ y : Word n, if dCode C (wordTransform p f y) = d then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hd y]
    _ = ∑ y : Word n, if dCode C y = d then 1 else 0 := by
          apply Finset.sum_bij (fun y _ => wordTransform p f y)
          · intro y _; simp
          · intro a _ b _ hab
            exact (wordTransform_bijective p f).1 hab
          · intro b _
            exact ⟨wordTransformInv p f b, by simp, wordTransform_inv_left p f b⟩
          · intro y _; rfl
end N4Code
