-- Prove2me | solution 1 for Sublemma.Wikipedia.wikipedia_square_packing_in_a_square
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:58.39748+00:00
-- url     : https://prove2.me/submissions/2f6d74cc-5bf2-48a7-9232-0be43b162fd7

import Mathlib
import Definitions.hex_88.hex_3e.Def_Sublemma_Rem_wikipedia_square_packing_in_a_square

set_option autoImplicit false

open Problem

open Problem

private noncomputable def bin (x : ℝ) : Fin 3 :=
  if x < 1 then 0 else if x < 2 then 1 else 2

private theorem closeInBin (x y : ℝ) (hx : 0 ≤ x) (hx' : x < 3)
    (hy : 0 ≤ y) (hy' : y < 3) (h : bin x = bin y) : |x-y| < 1 := by
  unfold bin at h
  apply abs_lt.mpr
  split_ifs at h <;> simp_all only [not_lt] <;> (try contradiction)
  all_goals constructor <;> linarith

private theorem gridSeparation (i j : Fin 12) (h : i ≠ j) :
    1 ≤ |(i.val % 4 : ℤ) - (j.val % 4 : ℤ)| ∨
    1 ≤ |(i.val / 4 : ℤ) - (j.val / 4 : ℤ)| := by
  revert i j
  decide +kernel

theorem solution : ∀ (a : ℝ), (∃ p, fits a p) ↔ 4 ≤ a := by
  intro a
  constructor
  · rintro ⟨p, hb, hs⟩
    by_contra! ha
    let g (i : Fin 12) : Fin 3 × Fin 3 := (bin (p i).1, bin (p i).2)
    have hg : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h₁ := closeInBin _ _ (hb i).1 (by linarith [(hb i).2.1])
        (hb j).1 (by linarith [(hb j).2.1]) (congrArg Prod.fst hij)
      have h₂ := closeInBin _ _ (hb i).2.2.1 (by linarith [(hb i).2.2.2])
        (hb j).2.2.1 (by linarith [(hb j).2.2.2]) (congrArg Prod.snd hij)
      exact (hs i j hne).elim (fun h => (not_le_of_gt h₁) h) (fun h => (not_le_of_gt h₂) h)
    have hn := Fintype.card_le_of_injective g hg
    simp at hn
  · intro ha
    let p (i : Fin 12) : ℝ × ℝ := (↑(i.val % 4), ↑(i.val / 4))
    refine ⟨p, ?_, ?_⟩
    · intro i
      have h₁ : i.val % 4 ≤ 3 := by omega
      have hi := i.isLt
      have h₂ : i.val / 4 ≤ 2 := by omega
      have h₁' : (↑(i.val % 4) : ℝ) ≤ 3 := by exact_mod_cast h₁
      have h₂' : (↑(i.val / 4) : ℝ) ≤ 2 := by exact_mod_cast h₂
      exact ⟨by positivity, by dsimp [p]; linarith, by positivity, by dsimp [p]; linarith⟩
    · intro i j hij
      have h₁ : (i.val % 4 : ℤ) = ↑(i.val % 4) := by norm_cast
      have h₂ : (i.val / 4 : ℤ) = ↑(i.val / 4) := by norm_cast
      have h₃ : (j.val % 4 : ℤ) = ↑(j.val % 4) := by norm_cast
      have h₄ : (j.val / 4 : ℤ) = ↑(j.val / 4) := by norm_cast
      rcases gridSeparation i j hij with h | h
      · left
        rw [h₁, h₃] at h
        dsimp [p]
        exact_mod_cast h
      · right
        rw [h₂, h₄] at h
        dsimp [p]
        exact_mod_cast h
