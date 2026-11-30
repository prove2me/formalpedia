-- Prove2me | solution 1 for SubspaceTheorem.padic_norm_bound_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T10:59:59.319064+00:00
-- url     : https://prove2.me/submissions/6c73edcb-ad32-4c39-bd62-226d9580b535

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

-- Target: SubspaceTheorem.padic_norm_bound_mulVec (76dac140-b2ab-4bc7-bfc6-0fac37b3a4e6)
theorem solution
    (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) [hp : Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℚ_[p])
    (x : Fin n → ℤ) :
    ∀ i : Fin n,
      ‖M.mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
        (haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun k => ‖M i k‖)) := by
  letI hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hxj_le : ∀ j : Fin n, ‖(x j : ℚ_[p])‖ ≤ 1 := by
    intro j
    rw [← Rat.cast_intCast (α := ℚ_[p]) (x j), Padic.eq_padicNorm]
    exact_mod_cast padicNorm.of_int (x j)
  have hterm : ∀ j : Fin n, ‖M i j * (x j : ℚ_[p])‖ ≤ ‖M i j‖ := by
    intro j
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hxj_le j)
  have ultra_sum : ∀ (m : ℕ) (f : Fin m → ℚ_[p]) (hm : 0 < m),
      ‖∑ j : Fin m, f j‖ ≤
        Finset.univ.sup' (haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; Finset.univ_nonempty) (fun j => ‖f j‖) := by
    intro m
    induction m with
    | zero => intro _ hm; exact absurd hm (lt_irrefl 0)
    | succ m ih =>
      intro f _
      letI hnem : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
      rw [Fin.sum_univ_succ]
      by_cases hm0 : m = 0
      · subst hm0
        simp [Finset.univ_unique]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        letI hnem' : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
        calc ‖f 0 + ∑ j : Fin m, f j.succ‖
            ≤ max ‖f 0‖ ‖∑ j : Fin m, f j.succ‖ :=
                Padic.nonarchimedean _ _
          _ ≤ max ‖f 0‖ (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m => ‖f j.succ‖)) := by
                apply max_le_max_left
                exact ih (fun j => f j.succ) hmpos
          _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => ‖f j‖) := by
                rw [max_le_iff]
                exact ⟨Finset.le_sup' (fun j => ‖f j‖) (Finset.mem_univ ⟨0, Nat.succ_pos m⟩),
                  Finset.sup'_le _ _ fun (j : Fin m) _ =>
                    Finset.le_sup' (fun k => ‖f k‖) (Finset.mem_univ (Fin.succ j))⟩
  calc ‖∑ j : Fin n, M i j * (x j : ℚ_[p])‖
      ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => ‖M i j * (x j : ℚ_[p])‖) :=
          ultra_sum n (fun j => M i j * (x j : ℚ_[p])) (by omega)
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k => ‖M i k‖) := by
          refine Finset.sup'_le _ _ fun j _ => ?_
          exact le_trans (hterm j) (Finset.le_sup' (fun k => ‖M i k‖) (Finset.mem_univ j))
