-- Prove2me | solution 1 for FftLogExpCore.hamming_metric_nd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:55:03.470571+00:00
-- url     : https://prove2.me/submissions/d49b3b7b-21be-4cf8-ba83-efab0da01e1e

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem solution {d : Nat} (x y z : Fin d → Bool) :
    hamming x x = 0 ∧
    hamming x y = hamming y x ∧
    hamming x z ≤ hamming x y + hamming y z := by
  have hzero : ∀ {m : Nat} (f : Fin m → Nat), (∀ i, f i = 0) → sumFin f = 0 := by
    intro m; induction m with
    | zero => intro f _; rfl
    | succ m ih => intro f hf; unfold sumFin; rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m)]
  have hadd : ∀ {m : Nat} (f g : Fin m → Nat), sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
    intro m; induction m with
    | zero => intro f g; rfl
    | succ m ih => intro f g; unfold sumFin; dsimp only; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
  have hle : ∀ {m : Nat} (f g : Fin m → Nat), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g := by
    intro m; induction m with
    | zero => intro f g _; exact Nat.le_refl 0
    | succ m ih =>
      intro f g hfg
      unfold sumFin
      have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hfg i.castSucc)
      have h2 := hfg (Fin.last m)
      omega
  refine ⟨?_, ?_, ?_⟩
  · unfold hamming; apply hzero; intro i; simp
  · unfold hamming; congr 1; funext i
    cases x i <;> cases y i <;> rfl
  · unfold hamming
    rw [← hadd]
    apply hle
    intro i
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> decide
