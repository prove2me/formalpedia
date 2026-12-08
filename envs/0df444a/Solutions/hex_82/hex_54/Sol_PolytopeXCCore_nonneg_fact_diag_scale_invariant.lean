-- Prove2me | solution 1 for PolytopeXCCore.nonneg_fact_diag_scale_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:38:14.942295+00:00
-- url     : https://prove2.me/submissions/0d0161e0-d0ad-4b5d-9b88-b74275df4059

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem solution {I J : Type}
    (S : I → J → Int) (r : Nat) (alpha : I → Int) (beta : J → Int)
    (halpha : ∀ i, 0 ≤ alpha i) (hbeta : ∀ j, 0 ≤ beta j)
    (hS : HasNonnegFact S r) :
    HasNonnegFact (fun i j => alpha i * S i j * beta j) r := by
  rcases hS with ⟨U, V, hU, hV, hEq⟩
  have hmul_left : ∀ {m : Nat} (c : Int) (f : Fin m → Int),
      sumFin (fun k => c * f k) = c * sumFin f := by
    intro m c f
    induction m with
    | zero => unfold sumFin; exact (Int.mul_zero c).symm
    | succ m ih => unfold sumFin; rw [ih (fun k => f k.castSucc), Int.mul_add]
  have hmul_right : ∀ {m : Nat} (f : Fin m → Int) (c : Int),
      sumFin (fun k => f k * c) = sumFin f * c := by
    intro m f c
    induction m with
    | zero => unfold sumFin; exact (Int.zero_mul c).symm
    | succ m ih => unfold sumFin; rw [ih (fun k => f k.castSucc), Int.add_mul]
  refine ⟨fun i k => alpha i * U i k, fun k j => V k j * beta j, ?_, ?_, ?_⟩
  · intro i k; exact Int.mul_nonneg (halpha i) (hU i k)
  · intro k j; exact Int.mul_nonneg (hV k j) (hbeta j)
  · intro i j
    dsimp only
    rw [hEq i j, ← hmul_left (alpha i), ← hmul_right _ (beta j)]
    congr 1; funext k
    rw [← Int.mul_assoc (alpha i) (U i k) (V k j), Int.mul_assoc (alpha i * U i k) (V k j) (beta j)]
