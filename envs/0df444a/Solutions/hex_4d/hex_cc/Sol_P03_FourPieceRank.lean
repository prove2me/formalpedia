-- Prove2me | solution 1 for P03_FourPieceRank
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:23:03.851961+00:00
-- url     : https://prove2.me/submissions/d46456f4-8924-4437-a4e0-b2ffc6bec753

import Definitions.hex_27.hex_77.Def_P03_FourPieceRankModel
import Theorems.hex_2e.hex_8b.Thm_P03_FourPieceWitness

namespace P03FourPieceRank
open P03FourPieces

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_prod (a b : Bool) : bit (prod a b) = bit a * bit b := by
  cases a <;> cases b <;> decide

/-- In the public statement `=` binds more tightly than XOR, so the last
    XOR input is the decision of an equality. Recover the literal equality. -/
theorem xorEquality : ∀ a b c d z : Bool,
    (a ^^ b ^^ c ^^ decide (d = z)) = true ↔ (a ^^ b ^^ c ^^ d) = z := by decide

theorem twoProducts (b : Table) (u v x y : Bits)
    (formula : ∀ i j, b i j = (prod (u i) (v j) ^^ prod (x i) (y j)))
    (diag : ∀ i, b i i = false) : Piece b u v x y := by
  have factor : mat b = cols u x * rows v y := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change bit (b i j) = bit (u i) * bit (v j) + bit (x i) * bit (y j)
    rw [formula, bit_xor, bit_prod, bit_prod]
  refine ⟨factor, ?_, ?_⟩
  · rw [factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · intro i
    change bit (b i i) = 0
    rw [diag]
    rfl

end P03FourPieceRank

open P03FourPieceRank P03FourPieces

theorem solution : P03FourPieceRank.Statement := by
  obtain ⟨diag, reconstruct⟩ := P03_FourPieceWitness
  refine ⟨twoProducts _ _ _ _ _ (fun _ _ => rfl) (fun i => (diag i).1),
    twoProducts _ _ _ _ _ (fun _ _ => rfl) (fun i => (diag i).2.1),
    twoProducts _ _ _ _ _ (fun _ _ => rfl) (fun i => (diag i).2.2.1),
    twoProducts _ _ _ _ _ (fun _ _ => rfl) (fun i => (diag i).2.2.2), ?_⟩
  ext i j
  have eq := (xorEquality _ _ _ _ _).mp (reconstruct i j)
  simp only [Matrix.add_apply, mat, Matrix.of_apply, ← eq, bit_xor]
