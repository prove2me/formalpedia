-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.sum_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:47:40.823225+00:00
-- url     : https://prove2.me/submissions/64e693a9-ee39-4979-935b-1cbd7547370d

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * ∑ p ∈ prs n, f p.1 p.2 + ∑ a, f a a := by
  have hsplit : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0)
      + (if a = b then f a a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.le, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le, hf a b]
  have hA : ∑ a, ∑ b, (if a < b then f a b else 0) = ∑ p ∈ prs n, f p.1 p.2 := by
    rw [prs, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hB : ∑ a, ∑ b, (if b < a then f b a else 0) = ∑ p ∈ prs n, f p.1 p.2 := by
    rw [Finset.sum_comm]; exact hA
  have hC : ∑ a, ∑ b, (if a = b then f a a else 0) = ∑ a, f a a := by simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0)
          + (if a = b then f a a else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
    _ = 2 * ∑ p ∈ prs n, f p.1 p.2 + ∑ a, f a a := by
        simp only [Finset.sum_add_distrib]
        rw [hA, hB, hC]; ring
end GlobalTheory.CompanionTheory.CoefId.Unique
