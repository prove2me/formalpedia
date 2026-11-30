-- Prove2me | solution 1 for N4Code.weight04Count_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:58.636108+00:00
-- url     : https://prove2.me/submissions/f748bf94-583c-4a3a-8cbb-84beddc1e1fb

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_68.hex_3f.Thm_N4Code_colWeight_flip
import Theorems.hex_96.hex_8c.Thm_N4Code_colWeight_le_4
import Theorems.hex_f0.hex_c8.Thm_N4Code_colWeight_rowPermute


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    weight04Count C = weight04Count C' := by
  rcases h with ⟨ρ, p, f, hh⟩
  unfold weight04Count
  have hiff : ∀ t : Fin n, (colWeight (C' (p t)) = 0 ∨ colWeight (C' (p t)) = 4) ↔
      (colWeight (C t) = 0 ∨ colWeight (C t) = 4) := by
    intro t
    have hrel : colWeight (C' (p t)) = colWeight (C t) ∨
        colWeight (C' (p t)) = 4 - colWeight (C t) := by
      rw [hh t]
      cases hf : f t <;> simp [colWeight_rowPermute, colWeight_flip]
    have hle : colWeight (C t) ≤ 4 := colWeight_le_4 (C t)
    constructor
    · intro hw
      rcases hw with hw0 | hw4
      · rcases hrel with h | h
        · left; omega
        · right; omega
      · rcases hrel with h | h
        · right; omega
        · left; omega
    · intro hw
      rcases hw with hw0 | hw4
      · rcases hrel with h | h
        · left; omega
        · right; omega
      · rcases hrel with h | h
        · right; omega
        · left; omega
  apply Finset.card_bij (fun t _ => p t)
  · intro t ht
    exact Finset.mem_filter.mpr ⟨by simp, (hiff t).mpr (Finset.mem_filter.mp ht).2⟩
  · intro a _ b _ hab
    exact p.injective hab
  · intro b hb
    refine ⟨p.symm b, ?_, by simp⟩
    have hb' : (colWeight (C' (p (p.symm b))) = 0 ∨ colWeight (C' (p (p.symm b))) = 4) := by
      simpa using (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨by simp, (hiff (p.symm b)).mp hb'⟩
end N4Code
