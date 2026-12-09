-- Prove2me | solution 1 for Cycbp.adj_skip
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:50:35.534513+00:00
-- url     : https://prove2.me/submissions/5636a0d7-afbb-4164-a7cc-be55508f2862

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) {u : ℕ → V} {p : ℕ}
    (hadj : ∀ t, t < (k - 1) ^ i → G.Adj (u (p + t)) (u (p + t + 1)))
    (hinj : ∀ s t, s ≤ (k - 1) ^ i → t ≤ (k - 1) ^ i → u (p + s) = u (p + t) → s = t) :
    (proc k G i).Adj (u p) (u (p + (k - 1) ^ i)) := by
  induction i generalizing p with
  | zero =>
    simp only [pow_zero, proc_zero]
    simpa using hadj 0 (by simp)
  | succ i ih =>
    have hpow : (k - 1) ^ (i + 1) = (k - 1) * (k - 1) ^ i := by rw [pow_succ]; ring
    have hBpos : 0 < (k - 1) ^ i := pow_pos (by omega) i
    rw [hpow] at hadj hinj ⊢
    generalize (k - 1) ^ i = B at hBpos hadj hinj ih ⊢
    have hmul : ∀ s, s ≤ k - 1 → s * B ≤ (k - 1) * B := fun s hs => Nat.mul_le_mul_right B hs
    have hsub : ∀ s, s < k - 1 → (proc k G i).Adj (u (p + s * B)) (u (p + (s + 1) * B)) := by
      intro s hs
      have h1 := hmul (s + 1) hs
      have hsB : (s + 1) * B = s * B + B := by ring
      have := ih (p := p + s * B)
        (fun t ht => by
          rw [add_assoc]
          exact hadj _ (by omega))
        (fun a b ha hb e => by
          rw [add_assoc, add_assoc] at e
          have := hinj (s * B + a) (s * B + b) (by omega) (by omega) e
          omega)
      rwa [add_assoc, ← hsB] at this
    have hpath : IsPathFn (proc k G i) k (fun j => u (p + j * B)) (u p) (u (p + (k - 1) * B)) :=
      { pos := by omega
        start := by simp
        stop := rfl
        adj := fun j hj => hsub j (by omega)
        inj := fun a b ha hb e => by
          have := hinj (a * B) (b * B) (hmul a (by omega)) (hmul b (by omega)) e
          exact Nat.eq_of_mul_eq_mul_right hBpos this }
    rw [proc_succ]
    refine Or.inr ⟨fun e => ?_, hpath.hasKPath⟩
    have := hinj 0 ((k - 1) * B) (by omega) le_rfl (by simpa using e)
    have : 0 < (k - 1) * B := Nat.mul_pos (by omega) hBpos
    omega
