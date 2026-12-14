-- Prove2me | solution 1 for ConstrNestedLogit.Scheme.fractional_utility_le
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:58.975107+00:00
-- url     : https://prove2.me/submissions/488d47fe-8961-434b-b333-fdb7e82b30e2

import Mathlib
import Definitions.hex_be.hex_4a.Def_NestedLogitVariants_LP_Model
import Definitions.hex_7c.hex_f9.Def_ConstrNestedLogit_Scheme_Model

open ConstrNestedLogit.Scheme ConstrNestedLogit.Space

theorem solution {ι : Type*} {n : ℕ}
    (I : NestedLogitVariants.LP.Instance ι n) (w : ι → Fin n → ℝ) (c : ι → ℝ)
    (hw : ∀ i j, 0 < w i j) (i : ι) (q : ℕ) (hq : 1 ≤ q) (u : ℝ) (hu : 0 ≤ u)
    (Sstar : Finset (Fin n)) (hSfeas : ConstrNestedLogit.Space.spaceFeasible w c i Sstar)
    (hSopt : ∀ S, ConstrNestedLogit.Space.spaceFeasible w c i S → obj10 I i u S ≤ obj10 I i u Sstar)
    (hcard : q < Sstar.card)
    (Jstar : Finset (Fin n)) (hJsub : Jstar ⊆ Sstar) (hJcard : Jstar.card = q)
    (hJtop : ∀ j ∈ Jstar, ∀ k ∈ Sstar \ Jstar, ConstrNestedLogit.Space.utility I i u k ≤ ConstrNestedLogit.Space.utility I i u j)
    (x : Fin n → ℝ) (hx : optimal17 I w c i u Jstar x)
    (j' : Fin n) (hj'0 : 0 < x j') (hj'1 : x j' < 1) :
    ConstrNestedLogit.Space.utility I i u j' ≤ obj10 I i u Sstar / q := by
  have hout : j' ∉ Jstar := fun h => hj'1.ne (hx.1.2.2.1 j' h)
  have hbound : ∀ j ∈ Jstar, utility I i u j' ≤ utility I i u j := by
    intro j hj
    exact le_of_not_gt fun h => hj'0.ne' (hx.1.2.2.2 j' hout ⟨j, hj, h⟩)
  have hJfeas : spaceFeasible w c i Jstar := by
    calc
      ∑ j ∈ Jstar, w i j ≤ ∑ j ∈ Sstar, w i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun j _ _ => (hw i j).le)
      _ ≤ c i := hSfeas
  apply (le_div_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).2
  calc
    utility I i u j' * q = ∑ _j ∈ Jstar, utility I i u j' := by
      rw [Finset.sum_const, hJcard, nsmul_eq_mul, mul_comm]
    _ ≤ obj10 I i u Jstar := Finset.sum_le_sum hbound
    _ ≤ obj10 I i u Sstar := hSopt Jstar hJfeas
