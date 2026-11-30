-- Prove2me | solution 1 for N4Code.hammingDist_row_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:17.673179+00:00
-- url     : https://prove2.me/submissions/6f40ffc4-fd5d-45b1-a295-814a9bc850aa

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_97.hex_67.Thm_N4Code_dRow_eq_hammingDist
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    ∃ ρ : Equiv (Fin 4) (Fin 4), ∀ i j : Fin 4,
      hammingDist (row C' i) (row C' j) = hammingDist (row C (ρ i)) (row C (ρ j)) := by
  rcases h with ⟨ρ, p, f, hh⟩
  refine ⟨ρ, ?_⟩
  intro i j
  rw [← dRow_eq_hammingDist, ← dRow_eq_hammingDist]
  rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
  apply Finset.sum_bij (fun t _ => p.symm t)
  · intro t _; simp
  · intro a _ b _ hab
    have hp : p (p.symm a) = p (p.symm b) := by rw [hab]
    simpa using hp
  · intro k _
    refine ⟨p k, by simp, ?_⟩
    exact p.symm_apply_apply k
  · intro t _
    have hh' : C' t = rowPermute ρ (if f (p.symm t) then flipCol (C (p.symm t)) else C (p.symm t)) := by
      simpa [p.apply_symm_apply] using hh (p.symm t)
    simp [row, colBit, hh', rowPermute]
    by_cases hf : f (p.symm t) <;> by_cases hb : C (p.symm t) (ρ i) = C (p.symm t) (ρ j) <;>
      simp [hf, hb, flipCol]
end N4Code
