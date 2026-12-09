-- Prove2me | solution 1 for PolyReconfigCore.gram_sum_squares_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:19:59.3905+00:00
-- url     : https://prove2.me/submissions/7330f61d-807f-45a5-8e66-6c2d3d228cd8

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK
import Theorems.hex_05.hex_4c.Thm_PolyReconfigCore_sq_eq_zero_iff
import Theorems.hex_5b.hex_8b.Thm_PolyReconfigCore_sq_nonneg

open PolyReconfigCore

theorem solution {n : Nat} (p : Fin n → Int) :
    sumFin (fun i => p i * p i) = 0 ↔ ∀ i : Fin n, p i = 0 := by
  have hsum_nn : ∀ {m : Nat} (f : Fin m → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin f := by
    intro m; induction m with
    | zero => intro f _; unfold sumFin; omega
    | succ m ih =>
      intro f hf; unfold sumFin
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf (Fin.last m); omega
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    constructor
    · intro hzero i
      unfold sumFin at hzero
      dsimp only at hzero
      have hpre_nn : 0 ≤ sumFin (fun j : Fin m => p j.castSucc * p j.castSucc) :=
        hsum_nn _ (fun j => sq_nonneg (p j.castSucc))
      have hlast_nn : 0 ≤ p (Fin.last m) * p (Fin.last m) := sq_nonneg (p (Fin.last m))
      have hpre0 : sumFin (fun j : Fin m => p j.castSucc * p j.castSucc) = 0 := by omega
      have hlast0 : p (Fin.last m) * p (Fin.last m) = 0 := by omega
      by_cases hil : i = Fin.last m
      · subst hil; exact (sq_eq_zero_iff _).mp hlast0
      · have hlt : i.val < m := by
          have := i.isLt
          have hne : i.val ≠ m := by intro hv; apply hil; apply Fin.ext; exact hv
          omega
        let i' : Fin m := ⟨i.val, hlt⟩
        have hcast : i'.castSucc = i := Fin.ext rfl
        rw [← hcast]
        exact (ih (fun j => p j.castSucc)).mp hpre0 i'
    · intro hall
      unfold sumFin; dsimp only
      have hpre := (ih (fun j => p j.castSucc)).mpr (fun j => hall j.castSucc)
      have hlast := hall (Fin.last m)
      rw [hpre, hlast]; simp
