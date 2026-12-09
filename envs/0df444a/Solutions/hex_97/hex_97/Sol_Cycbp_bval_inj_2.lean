-- Prove2me | solution 2 for Cycbp.bval_inj
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:11:20.566287+00:00
-- url     : https://prove2.me/submissions/61a4d4db-0896-4744-8b50-50023f40daf5

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

theorem val_mem (b : Blk) {u : ℕ} (hu : u < b.len) : b.lo ≤ b.val u ∧ b.val u ≤ b.hi := by
  rcases b with ⟨s, up, len⟩
  dsimp only at hu
  cases up <;> simp only [lo, hi, val, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem val_inj (b : Blk) {u v : ℕ} (h : b.val u = b.val v) : u = v := by
  rcases b with ⟨s, up, len⟩
  cases up <;> simp only [val, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

end Blk

theorem bval_mem : ∀ (bs : List Blk) (t : ℕ), t < btot bs → ∃ b ∈ bs, ∃ u < b.len, bval bs t = b.val u
  | [], t, h => by simp [btot] at h
  | b :: bs, t, h => by
    by_cases ht : t < b.len
    · exact ⟨b, by simp, t, ht, by simp [bval, ht]⟩
    · obtain ⟨b', hb', u, hu, e⟩ := bval_mem bs (t - b.len) (by simp only [btot] at h; omega)
      exact ⟨b', by simp [hb'], u, hu, by simp [bval, ht, e]⟩

end Cycbp

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u

theorem solution : ∀ (bs : List Blk), bs.Pairwise Disj → ∀ t₁ t₂, t₁ < btot bs → t₂ < btot bs →
    bval bs t₁ = bval bs t₂ → t₁ = t₂
  | [], _, _, _, h, _, _ => by simp [btot] at h
  | b :: bs, hd, t₁, t₂, h₁, h₂, e => by
    rw [List.pairwise_cons] at hd
    simp only [btot] at h₁ h₂
    by_cases c₁ : t₁ < b.len <;> by_cases c₂ : t₂ < b.len
    · simp only [bval, c₁, c₂, ite_true] at e
      exact b.val_inj e
    · simp only [bval, c₁, c₂, ite_true, ite_false] at e
      obtain ⟨b', hb', u, hu, e'⟩ := bval_mem bs (t₂ - b.len) (by omega)
      have m1 := b.val_mem c₁
      have m2 := b'.val_mem hu
      have := hd.1 b' hb'
      unfold Disj at this
      omega
    · simp only [bval, c₁, c₂, ite_true, ite_false] at e
      obtain ⟨b', hb', u, hu, e'⟩ := bval_mem bs (t₁ - b.len) (by omega)
      have m1 := b.val_mem c₂
      have m2 := b'.val_mem hu
      have := hd.1 b' hb'
      unfold Disj at this
      omega
    · simp only [bval, c₁, c₂, ite_false] at e
      have := solution bs hd.2 _ _ (by omega) (by omega) e
      omega
