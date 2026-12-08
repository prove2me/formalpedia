-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.HexD6HevSliceC1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T10:24:38.220727+00:00
-- url     : https://prove2.me/submissions/719c9b2f-e63a-46cf-89ec-ac711b8905ea

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck


lemma hEleaf (s q t : ℤ) (n : ℤ) :
    MvPolynomial.eval (v3Int s q t) (MvPolynomial.C n) = n := by
  have h := (poly3ToIntRel s q t).rel_ofInt n
  have hC : (n : P3Z) = MvPolynomial.C n :=
    (map_intCast (MvPolynomial.C : ℤ →+* P3Z) n).symm
  dsimp only [poly3Ops, ringOps, intOps] at h
  rw [hC] at h
  exact h
lemma hEX0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 0) = s := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEX1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 1) = q := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEX2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 2) = t := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEval_Rzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc0 = IRzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))) = (((59290 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 52 + (59290 : ℤ) * Int.pow s 15 * Int.pow q 3 * Int.pow t 78))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (59290)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (59290)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 78 (hEX2 s q t))))
lemma hEval_Rzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc1 = IRzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((210210 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 65 + (330330 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (210210)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (330330)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Rzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc2 = IRzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4))) = (((210210 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 39 + (330330 : ℤ) * Int.pow s 3 * Int.pow q 4 * Int.pow t 53))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (210210)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (330330)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))))
lemma hEval_Rzc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc3 = IRzc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((105105 : ℤ) * Int.pow s 4 * Int.pow q 39 * Int.pow t 29 + (165165 : ℤ) * Int.pow s 17 * Int.pow q 39 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (105105)) (E.rel_pow 4 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (165165)) (E.rel_pow 17 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc4 = IRzc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((105105 : ℤ) * Int.pow s 30 * Int.pow q 3 * Int.pow t 3 + (165165 : ℤ) * Int.pow s 4 * Int.pow q 3 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (105105)) (E.rel_pow 30 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (165165)) (E.rel_pow 4 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc5 = IRzc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) = (((118580 : ℤ) * Int.pow s 44 * Int.pow t 16 + (118580 : ℤ) * Int.pow s 18 * Int.pow t 42))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (118580)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (118580)) (E.rel_pow 18 (hEX0 s q t))) (E.rel_pow 42 (hEX2 s q t))))
lemma hEval_Rzc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc6 = IRzc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((105105 : ℤ) * Int.pow s 6 * Int.pow q 13 * Int.pow t 29 + (165165 : ℤ) * Int.pow s 19 * Int.pow q 13 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (105105)) (E.rel_pow 6 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (165165)) (E.rel_pow 19 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc7 = IRzc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((105105 : ℤ) * Int.pow s 32 * Int.pow q 1 * Int.pow t 3 + (165165 : ℤ) * Int.pow s 6 * Int.pow q 1 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (105105)) (E.rel_pow 32 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (165165)) (E.rel_pow 6 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzc8 = IRzc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2312310 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((2312310 : ℤ) * Int.pow s 6 * Int.pow q 3 * Int.pow t 39 + (-924924 : ℤ) * Int.pow s 9 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2312310)) (E.rel_pow 6 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-924924)) (E.rel_pow 9 (hEX0 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Rzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzg0 = IRzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzc0 + PRzc1) + PRzc2) + PRzc3) + PRzc4) + PRzc5) + PRzc6) + PRzc7)) = ((((((((IRzc0 s q t + IRzc1 s q t) + IRzc2 s q t) + IRzc3 s q t) + IRzc4 s q t) + IRzc5 s q t) + IRzc6 s q t) + IRzc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzc0, hEval_Rzc1, hEval_Rzc2, hEval_Rzc3, hEval_Rzc4, hEval_Rzc5, hEval_Rzc6, hEval_Rzc7]
lemma hEval_Rzg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzg1 = IRzg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) (PRzc8) = (IRzc8 s q t)
  simp only [MvPolynomial.eval_add, hEval_Rzc8]
lemma hEval_Rz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRz = IRz s q t := by
  show MvPolynomial.eval (v3Int s q t) ((PRzg0 + PRzg1)) = ((IRzg0 s q t + IRzg1 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzg0, hEval_Rzg1]
lemma hEval_Fzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc0 = IFzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))) = (((1001 : ℤ) * Int.pow s 78 + (1001 : ℤ) * Int.pow t 78))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX0 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX2 s q t))))
lemma hEval_Fzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc1 = IFzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((1001 : ℤ) * Int.pow t 6 + (385 : ℤ) * Int.pow q 26 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Fzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc2 = IFzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))) = (((385 : ℤ) * Int.pow q 26 * Int.pow t 16 + (1001 : ℤ) * Int.pow q 78))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX1 s q t))))
lemma hEval_Fzc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc3 = IFzc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((715 : ℤ) * Int.pow s 13 * Int.pow q 40 * Int.pow t 13 + (455 : ℤ) * Int.pow q 40 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_Fzc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc4 = IFzc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((385 : ℤ) * Int.pow s 39 * Int.pow q 2 * Int.pow t 1 + (385 : ℤ) * Int.pow s 13 * Int.pow q 2 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Fzc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc5 = IFzc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((715 : ℤ) * Int.pow s 13 * Int.pow q 16 * Int.pow t 13 + (455 : ℤ) * Int.pow q 16 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_Fzc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc6 = IFzc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((1001 : ℤ) * Int.pow q 6 + (455 : ℤ) * Int.pow s 1 * Int.pow q 39 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Fzc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc7 = IFzc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3)) = (((715 : ℤ) * Int.pow s 14 * Int.pow q 39 * Int.pow t 1 + (455 : ℤ) * Int.pow s 27 * Int.pow q 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))))
lemma hEval_Fzc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc8 = IFzc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((715 : ℤ) * Int.pow s 1 * Int.pow q 3 * Int.pow t 14 + (385 : ℤ) * Int.pow s 41 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_Fzc9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc9 = IFzc9 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((385 : ℤ) * Int.pow s 15 * Int.pow t 39 + (455 : ℤ) * Int.pow s 3 * Int.pow q 13 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Fzc10 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc10 = IFzc10 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1)) = (((715 : ℤ) * Int.pow s 16 * Int.pow q 13 * Int.pow t 1 + (455 : ℤ) * Int.pow s 29 * Int.pow q 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))))
lemma hEval_Fzc11 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc11 = IFzc11 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6)) = (((715 : ℤ) * Int.pow s 3 * Int.pow q 1 * Int.pow t 14 + (1001 : ℤ) * Int.pow s 6))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX0 s q t))))
lemma hEval_Fzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzg0 = IFzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PFzc0 + PFzc1) + PFzc2) + PFzc3) + PFzc4) + PFzc5) + PFzc6) + PFzc7)) = ((((((((IFzc0 s q t + IFzc1 s q t) + IFzc2 s q t) + IFzc3 s q t) + IFzc4 s q t) + IFzc5 s q t) + IFzc6 s q t) + IFzc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzc0, hEval_Fzc1, hEval_Fzc2, hEval_Fzc3, hEval_Fzc4, hEval_Fzc5, hEval_Fzc6, hEval_Fzc7]
lemma hEval_Fzg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzg1 = IFzg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((PFzc8 + PFzc9) + PFzc10) + PFzc11)) = ((((IFzc8 s q t + IFzc9 s q t) + IFzc10 s q t) + IFzc11 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzc8, hEval_Fzc9, hEval_Fzc10, hEval_Fzc11]
lemma hEval_Fz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFz = IFz s q t := by
  show MvPolynomial.eval (v3Int s q t) ((PFzg0 + PFzg1)) = ((IFzg0 s q t + IFzg1 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzg0, hEval_Fzg1]
lemma hEval_Qzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PQzc0 = IQzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((525 : ℤ) * Int.pow q 13 * Int.pow t 29 + (825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (525)) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Qzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PQzc1 = IQzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 3 + (825 : ℤ) * Int.pow q 1 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (825)) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Qzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PQzc2 = IQzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((2310 : ℤ) * Int.pow q 3 * Int.pow t 39 + (-924 : ℤ) * Int.pow s 3 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (2310)) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-924)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Qzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PQzg0 = IQzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) (((PQzc0 + PQzc1) + PQzc2)) = (((IQzc0 s q t + IQzc1 s q t) + IQzc2 s q t))
  simp only [MvPolynomial.eval_add, hEval_Qzc0, hEval_Qzc1, hEval_Qzc2]
lemma hEval_Qz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PQz = IQz s q t := by
  show MvPolynomial.eval (v3Int s q t) (PQzg0) = (IQzg0 s q t)
  simp only [MvPolynomial.eval_add, hEval_Qzg0]
lemma hEval_Rzrc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc0 = IRzrc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 8))) = (((-525525 : ℤ) * Int.pow s 78 * Int.pow q 13 * Int.pow t 29 + (-525525 : ℤ) * Int.pow q 13 * Int.pow t 107))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 78 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 107 (hEX2 s q t))))
lemma hEval_Rzrc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc1 = IRzrc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 6))) = (((-825825 : ℤ) * Int.pow s 91 * Int.pow q 13 * Int.pow t 4 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 82))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 91 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 82 (hEX2 s q t))))
lemma hEval_Rzrc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc2 = IRzrc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (9 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 10)) = (((-525525 : ℤ) * Int.pow q 13 * Int.pow t 35 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 10))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 35 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 10 (hEX2 s q t))))
lemma hEval_Rzrc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc3 = IRzrc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 5) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 3))) = (((-202125 : ℤ) * Int.pow q 39 * Int.pow t 69 + (-317625 : ℤ) * Int.pow s 13 * Int.pow q 39 * Int.pow t 44))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 69 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 44 (hEX2 s q t))))
lemma hEval_Rzrc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc4 = IRzrc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 1))) = (((-202125 : ℤ) * Int.pow q 39 * Int.pow t 45 + (-317625 : ℤ) * Int.pow s 13 * Int.pow q 39 * Int.pow t 20))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 45 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 20 (hEX2 s q t))))
lemma hEval_Rzrc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc5 = IRzrc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-525525 : ℤ) * Int.pow q 91 * Int.pow t 29 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 91 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 91 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 91 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc6 = IRzrc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 6))) = (((-525525 : ℤ) * Int.pow s 104 * Int.pow q 1 * Int.pow t 3 + (-525525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 81))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 104 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 81 (hEX2 s q t))))
lemma hEval_Rzrc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc7 = IRzrc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 7))) = (((-825825 : ℤ) * Int.pow s 78 * Int.pow q 1 * Int.pow t 17 + (-825825 : ℤ) * Int.pow q 1 * Int.pow t 95))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 78 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 95 (hEX2 s q t))))
lemma hEval_Rzrc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc8 = IRzrc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 9 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (10 + 13 * 1))) = (((-525525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 9 + (-825825 : ℤ) * Int.pow q 1 * Int.pow t 23))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 9 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 23 (hEX2 s q t))))
lemma hEval_Rzrc9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc9 = IRzrc9 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 4))) = (((-202125 : ℤ) * Int.pow s 26 * Int.pow q 27 * Int.pow t 43 + (-317625 : ℤ) * Int.pow q 27 * Int.pow t 57))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 57 (hEX2 s q t))))
lemma hEval_Rzrc10 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc10 = IRzrc10 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 2))) = (((-202125 : ℤ) * Int.pow s 26 * Int.pow q 27 * Int.pow t 19 + (-317625 : ℤ) * Int.pow q 27 * Int.pow t 33))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 33 (hEX2 s q t))))
lemma hEval_Rzrc11 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc11 = IRzrc11 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((-375375 : ℤ) * Int.pow s 13 * Int.pow q 53 * Int.pow t 42 + (-589875 : ℤ) * Int.pow s 26 * Int.pow q 53 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc12 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc12 = IRzrc12 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 6)) = (((-238875 : ℤ) * Int.pow q 53 * Int.pow t 31 + (-375375 : ℤ) * Int.pow s 13 * Int.pow q 53 * Int.pow t 6))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 31 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 6 (hEX2 s q t))))
lemma hEval_Rzrc13 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc13 = IRzrc13 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((-525525 : ℤ) * Int.pow s 26 * Int.pow q 79 * Int.pow t 3 + (-825825 : ℤ) * Int.pow q 79 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc14 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc14 = IRzrc14 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5)) = (((-202125 : ℤ) * Int.pow s 39 * Int.pow q 15 * Int.pow t 30 + (-317625 : ℤ) * Int.pow s 52 * Int.pow q 15 * Int.pow t 5))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))))
lemma hEval_Rzrc15 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc15 = IRzrc15 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 2) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 7)) = (((-202125 : ℤ) * Int.pow s 13 * Int.pow q 15 * Int.pow t 32 + (-317625 : ℤ) * Int.pow s 26 * Int.pow q 15 * Int.pow t 7))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 32 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 7 (hEX2 s q t))))
lemma hEval_Rzrc16 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc16 = IRzrc16 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))) = (((-375375 : ℤ) * Int.pow s 39 * Int.pow q 41 * Int.pow t 16 + (-589875 : ℤ) * Int.pow s 13 * Int.pow q 41 * Int.pow t 30))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))))
lemma hEval_Rzrc17 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc17 = IRzrc17 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) = (((-238875 : ℤ) * Int.pow s 26 * Int.pow q 41 * Int.pow t 5 + (-375375 : ℤ) * Int.pow q 41 * Int.pow t 19))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))))
lemma hEval_Rzrc18 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc18 = IRzrc18 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 9))) = (((-2312310 : ℤ) * Int.pow s 78 * Int.pow q 3 * Int.pow t 39 + (-2312310 : ℤ) * Int.pow q 3 * Int.pow t 117))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-2312310)) (E.rel_pow 78 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-2312310)) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 117 (hEX2 s q t))))
lemma hEval_Rzrc19 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc19 = IRzrc19 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))) = (((-202125 : ℤ) * Int.pow s 65 * Int.pow q 3 * Int.pow t 4 + (-317625 : ℤ) * Int.pow s 39 * Int.pow q 3 * Int.pow t 18))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 18 (hEX2 s q t))))
lemma hEval_Rzrc20 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc20 = IRzrc20 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 3))) = (((-202125 : ℤ) * Int.pow s 39 * Int.pow q 3 * Int.pow t 6 + (-2312310 : ℤ) * Int.pow q 3 * Int.pow t 45))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 6 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-2312310)) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 45 (hEX2 s q t))))
lemma hEval_Rzrc21 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc21 = IRzrc21 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 1) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) = (((-317625 : ℤ) * Int.pow s 13 * Int.pow q 3 * Int.pow t 20 + (-889350 : ℤ) * Int.pow q 29 * Int.pow t 79))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 20 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-889350)) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 79 (hEX2 s q t))))
lemma hEval_Rzrc22 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc22 = IRzrc22 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4))) = (((-375375 : ℤ) * Int.pow s 13 * Int.pow q 29 * Int.pow t 42 + (-889350 : ℤ) * Int.pow q 29 * Int.pow t 55))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-889350)) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 55 (hEX2 s q t))))
lemma hEval_Rzrc23 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc23 = IRzrc23 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2))) = (((-589875 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17 + (-238875 : ℤ) * Int.pow q 29 * Int.pow t 31))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 31 (hEX2 s q t))))
lemma hEval_Rzrc24 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc24 = IRzrc24 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((-375375 : ℤ) * Int.pow s 13 * Int.pow q 29 * Int.pow t 6 + (-2312310 : ℤ) * Int.pow q 81 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 6 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-2312310)) (E.rel_pow 81 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_Rzrc25 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc25 = IRzrc25 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))) = (((-375375 : ℤ) * Int.pow s 39 * Int.pow q 17 * Int.pow t 16 + (-589875 : ℤ) * Int.pow s 13 * Int.pow q 17 * Int.pow t 30))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))))
lemma hEval_Rzrc26 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc26 = IRzrc26 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) = (((-238875 : ℤ) * Int.pow s 26 * Int.pow q 17 * Int.pow t 5 + (-375375 : ℤ) * Int.pow q 17 * Int.pow t 19))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))))
lemma hEval_Rzrc27 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc27 = IRzrc27 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) = (((-1651650 : ℤ) * Int.pow s 13 * Int.pow q 43 * Int.pow t 52 + (-1051050 : ℤ) * Int.pow q 43 * Int.pow t 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1651650)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-1051050)) (E.rel_pow 43 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))))
lemma hEval_Rzrc28 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc28 = IRzrc28 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) = (((-889350 : ℤ) * Int.pow s 39 * Int.pow q 5 * Int.pow t 40 + (-889350 : ℤ) * Int.pow s 13 * Int.pow q 5 * Int.pow t 42))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-889350)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 5 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-889350)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 5 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))))
lemma hEval_Rzrc29 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc29 = IRzrc29 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) = (((-1651650 : ℤ) * Int.pow s 13 * Int.pow q 19 * Int.pow t 52 + (-1051050 : ℤ) * Int.pow q 19 * Int.pow t 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1651650)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-1051050)) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))))
lemma hEval_Rzrc30 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc30 = IRzrc30 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-525525 : ℤ) * Int.pow q 19 * Int.pow t 29 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 19 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc31 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc31 = IRzrc31 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((-525525 : ℤ) * Int.pow s 26 * Int.pow q 7 * Int.pow t 3 + (-825825 : ℤ) * Int.pow q 7 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 7 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 7 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc32 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc32 = IRzrc32 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4))) = (((-2312310 : ℤ) * Int.pow q 9 * Int.pow t 39 + (-238875 : ℤ) * Int.pow s 1 * Int.pow q 52 * Int.pow t 55))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-2312310)) (E.rel_pow 9 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 55 (hEX2 s q t))))
lemma hEval_Rzrc33 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc33 = IRzrc33 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 5)) = (((-750750 : ℤ) * Int.pow s 14 * Int.pow q 52 * Int.pow t 30 + (-589875 : ℤ) * Int.pow s 27 * Int.pow q 52 * Int.pow t 5))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))))
lemma hEval_Rzrc34 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc34 = IRzrc34 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-238875 : ℤ) * Int.pow s 27 * Int.pow q 40 * Int.pow t 29 + (-375375 : ℤ) * Int.pow s 40 * Int.pow q 40 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc35 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc35 = IRzrc35 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))) = (((-375375 : ℤ) * Int.pow s 1 * Int.pow q 40 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 14 * Int.pow q 40 * Int.pow t 18))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 18 (hEX2 s q t))))
lemma hEval_Rzrc36 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc36 = IRzrc36 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-238875 : ℤ) * Int.pow s 27 * Int.pow q 16 * Int.pow t 29 + (-375375 : ℤ) * Int.pow s 40 * Int.pow q 16 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc37 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc37 = IRzrc37 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))) = (((-375375 : ℤ) * Int.pow s 1 * Int.pow q 16 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 14 * Int.pow q 16 * Int.pow t 18))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-375375)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 18 (hEX2 s q t))))
lemma hEval_Rzrc38 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc38 = IRzrc38 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((-1051050 : ℤ) * Int.pow s 1 * Int.pow q 42 * Int.pow t 65 + (-1651650 : ℤ) * Int.pow s 14 * Int.pow q 42 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1051050)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 42 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1651650)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 42 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Rzrc39 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc39 = IRzrc39 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((-238875 : ℤ) * Int.pow s 53 * Int.pow q 4 * Int.pow t 3 + (-750750 : ℤ) * Int.pow s 27 * Int.pow q 4 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc40 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc40 = IRzrc40 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((-589875 : ℤ) * Int.pow s 1 * Int.pow q 4 * Int.pow t 31 + (-1051050 : ℤ) * Int.pow s 27 * Int.pow q 6 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 31 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1051050)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_Rzrc41 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc41 = IRzrc41 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) = (((-1651650 : ℤ) * Int.pow s 1 * Int.pow q 6 * Int.pow t 53 + (-202125 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 42))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1651650)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))))
lemma hEval_Rzrc42 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc42 = IRzrc42 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 5) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((-202125 : ℤ) * Int.pow s 15 * Int.pow q 13 * Int.pow t 68 + (-317625 : ℤ) * Int.pow s 54 * Int.pow q 13 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 68 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc43 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc43 = IRzrc43 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) = (((-317625 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 43 + (-202125 : ℤ) * Int.pow s 67 * Int.pow q 1 * Int.pow t 16))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))))
lemma hEval_Rzrc44 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc44 = IRzrc44 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))) = (((-202125 : ℤ) * Int.pow s 41 * Int.pow q 1 * Int.pow t 42 + (-317625 : ℤ) * Int.pow s 41 * Int.pow q 1 * Int.pow t 30))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-202125)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))))
lemma hEval_Rzrc45 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc45 = IRzrc45 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 4) + MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) = (((-317625 : ℤ) * Int.pow s 15 * Int.pow q 1 * Int.pow t 56 + (-830060 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 52))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-317625)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 56 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-830060)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))))
lemma hEval_Rzrc46 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc46 = IRzrc46 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-830060 : ℤ) * Int.pow s 15 * Int.pow q 3 * Int.pow t 78 + (924924 : ℤ) * Int.pow s 81 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-830060)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 78 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (924924)) (E.rel_pow 81 (hEX0 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Rzrc47 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc47 = IRzrc47 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 6) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 9)) = (((924924 : ℤ) * Int.pow s 3 * Int.pow t 81 + (924924 : ℤ) * Int.pow s 3 * Int.pow t 9))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (924924)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 81 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (924924)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 9 (hEX2 s q t))))
lemma hEval_Rzrc48 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc48 = IRzrc48 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4) + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))) = (((-238875 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 55 + (-750750 : ℤ) * Int.pow s 16 * Int.pow q 26 * Int.pow t 30))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 55 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 30 (hEX2 s q t))))
lemma hEval_Rzrc49 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc49 = IRzrc49 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 5)) = (((355740 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 29 * Int.pow q 26 * Int.pow t 5))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (355740)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))))
lemma hEval_Rzrc50 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc50 = IRzrc50 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((355740 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 19 + (924924 : ℤ) * Int.pow s 3 * Int.pow q 78 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (355740)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (924924)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 78 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Rzrc51 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc51 = IRzrc51 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-477750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-477750 : ℤ) * Int.pow s 29 * Int.pow q 14 * Int.pow t 29 + (-750750 : ℤ) * Int.pow s 42 * Int.pow q 14 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-477750)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc52 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc52 = IRzrc52 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-1179750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))) = (((-750750 : ℤ) * Int.pow s 3 * Int.pow q 14 * Int.pow t 43 + (-1179750 : ℤ) * Int.pow s 16 * Int.pow q 14 * Int.pow t 18))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 43 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1179750)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 18 (hEX2 s q t))))
lemma hEval_Rzrc53 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc53 = IRzrc53 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 5)) = (((660660 : ℤ) * Int.pow s 16 * Int.pow q 40 * Int.pow t 16 + (420420 : ℤ) * Int.pow s 3 * Int.pow q 40 * Int.pow t 5))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (660660)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (420420)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))))
lemma hEval_Rzrc54 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc54 = IRzrc54 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-238875 : ℤ) * Int.pow s 55 * Int.pow q 2 * Int.pow t 3 + (355740 : ℤ) * Int.pow s 42 * Int.pow q 2 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-238875)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (355740)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc55 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc55 = IRzrc55 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2))) = (((-750750 : ℤ) * Int.pow s 29 * Int.pow q 2 * Int.pow t 17 + (-589875 : ℤ) * Int.pow s 3 * Int.pow q 2 * Int.pow t 31))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-750750)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-589875)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 31 (hEX2 s q t))))
lemma hEval_Rzrc56 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc56 = IRzrc56 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))) = (((355740 : ℤ) * Int.pow s 16 * Int.pow q 2 * Int.pow t 6 + (-840840 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 65))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (355740)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 6 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-840840)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))))
lemma hEval_Rzrc57 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc57 = IRzrc57 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) = (((-1321320 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 40 + (660660 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 16))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1321320)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (660660)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))))
lemma hEval_Rzrc58 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc58 = IRzrc58 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((420420 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 5 + (-840840 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (420420)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 5 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-840840)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_Rzrc59 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc59 = IRzrc59 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-1321320 : ℤ) * Int.pow s 3 * Int.pow q 4 * Int.pow t 53 + (924924 : ℤ) * Int.pow s 3 * Int.pow q 6 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1321320)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (924924)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Rzrc60 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc60 = IRzrc60 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((525525 : ℤ) * Int.pow s 4 * Int.pow q 39 * Int.pow t 29 + (825825 : ℤ) * Int.pow s 17 * Int.pow q 39 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 4 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 17 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Rzrc61 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc61 = IRzrc61 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((525525 : ℤ) * Int.pow s 30 * Int.pow q 3 * Int.pow t 3 + (825825 : ℤ) * Int.pow s 4 * Int.pow q 3 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 30 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 4 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Rzrc62 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrc62 = IRzrc62 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) = (((474320 : ℤ) * Int.pow s 44 * Int.pow t 16 + (474320 : ℤ) * Int.pow s 18 * Int.pow t 42))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (474320)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (474320)) (E.rel_pow 18 (hEX0 s q t))) (E.rel_pow 42 (hEX2 s q t))))
lemma hEval_Rzrg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg0 = IRzrg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc0 + PRzrc1) + PRzrc2) + PRzrc3) + PRzrc4) + PRzrc5) + PRzrc6) + PRzrc7)) = ((((((((IRzrc0 s q t + IRzrc1 s q t) + IRzrc2 s q t) + IRzrc3 s q t) + IRzrc4 s q t) + IRzrc5 s q t) + IRzrc6 s q t) + IRzrc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc0, hEval_Rzrc1, hEval_Rzrc2, hEval_Rzrc3, hEval_Rzrc4, hEval_Rzrc5, hEval_Rzrc6, hEval_Rzrc7]
lemma hEval_Rzrg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg1 = IRzrg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc8 + PRzrc9) + PRzrc10) + PRzrc11) + PRzrc12) + PRzrc13) + PRzrc14) + PRzrc15)) = ((((((((IRzrc8 s q t + IRzrc9 s q t) + IRzrc10 s q t) + IRzrc11 s q t) + IRzrc12 s q t) + IRzrc13 s q t) + IRzrc14 s q t) + IRzrc15 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc8, hEval_Rzrc9, hEval_Rzrc10, hEval_Rzrc11, hEval_Rzrc12, hEval_Rzrc13, hEval_Rzrc14, hEval_Rzrc15]
lemma hEval_Rzrg2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg2 = IRzrg2 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc16 + PRzrc17) + PRzrc18) + PRzrc19) + PRzrc20) + PRzrc21) + PRzrc22) + PRzrc23)) = ((((((((IRzrc16 s q t + IRzrc17 s q t) + IRzrc18 s q t) + IRzrc19 s q t) + IRzrc20 s q t) + IRzrc21 s q t) + IRzrc22 s q t) + IRzrc23 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc16, hEval_Rzrc17, hEval_Rzrc18, hEval_Rzrc19, hEval_Rzrc20, hEval_Rzrc21, hEval_Rzrc22, hEval_Rzrc23]
lemma hEval_Rzrg3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg3 = IRzrg3 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc24 + PRzrc25) + PRzrc26) + PRzrc27) + PRzrc28) + PRzrc29) + PRzrc30) + PRzrc31)) = ((((((((IRzrc24 s q t + IRzrc25 s q t) + IRzrc26 s q t) + IRzrc27 s q t) + IRzrc28 s q t) + IRzrc29 s q t) + IRzrc30 s q t) + IRzrc31 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc24, hEval_Rzrc25, hEval_Rzrc26, hEval_Rzrc27, hEval_Rzrc28, hEval_Rzrc29, hEval_Rzrc30, hEval_Rzrc31]
lemma hEval_Rzrg4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg4 = IRzrg4 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc32 + PRzrc33) + PRzrc34) + PRzrc35) + PRzrc36) + PRzrc37) + PRzrc38) + PRzrc39)) = ((((((((IRzrc32 s q t + IRzrc33 s q t) + IRzrc34 s q t) + IRzrc35 s q t) + IRzrc36 s q t) + IRzrc37 s q t) + IRzrc38 s q t) + IRzrc39 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc32, hEval_Rzrc33, hEval_Rzrc34, hEval_Rzrc35, hEval_Rzrc36, hEval_Rzrc37, hEval_Rzrc38, hEval_Rzrc39]
lemma hEval_Rzrg5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg5 = IRzrg5 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc40 + PRzrc41) + PRzrc42) + PRzrc43) + PRzrc44) + PRzrc45) + PRzrc46) + PRzrc47)) = ((((((((IRzrc40 s q t + IRzrc41 s q t) + IRzrc42 s q t) + IRzrc43 s q t) + IRzrc44 s q t) + IRzrc45 s q t) + IRzrc46 s q t) + IRzrc47 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc40, hEval_Rzrc41, hEval_Rzrc42, hEval_Rzrc43, hEval_Rzrc44, hEval_Rzrc45, hEval_Rzrc46, hEval_Rzrc47]
lemma hEval_Rzrg6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg6 = IRzrg6 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrc48 + PRzrc49) + PRzrc50) + PRzrc51) + PRzrc52) + PRzrc53) + PRzrc54) + PRzrc55)) = ((((((((IRzrc48 s q t + IRzrc49 s q t) + IRzrc50 s q t) + IRzrc51 s q t) + IRzrc52 s q t) + IRzrc53 s q t) + IRzrc54 s q t) + IRzrc55 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc48, hEval_Rzrc49, hEval_Rzrc50, hEval_Rzrc51, hEval_Rzrc52, hEval_Rzrc53, hEval_Rzrc54, hEval_Rzrc55]
lemma hEval_Rzrg7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzrg7 = IRzrg7 s q t := by
  show MvPolynomial.eval (v3Int s q t) (((((((PRzrc56 + PRzrc57) + PRzrc58) + PRzrc59) + PRzrc60) + PRzrc61) + PRzrc62)) = (((((((IRzrc56 s q t + IRzrc57 s q t) + IRzrc58 s q t) + IRzrc59 s q t) + IRzrc60 s q t) + IRzrc61 s q t) + IRzrc62 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrc56, hEval_Rzrc57, hEval_Rzrc58, hEval_Rzrc59, hEval_Rzrc60, hEval_Rzrc61, hEval_Rzrc62]
lemma hEval_Rzr (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PRzr = IRzr s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PRzrg0 + PRzrg1) + PRzrg2) + PRzrg3) + PRzrg4) + PRzrg5) + PRzrg6) + PRzrg7)) = ((((((((IRzrg0 s q t + IRzrg1 s q t) + IRzrg2 s q t) + IRzrg3 s q t) + IRzrg4 s q t) + IRzrg5 s q t) + IRzrg6 s q t) + IRzrg7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Rzrg0, hEval_Rzrg1, hEval_Rzrg2, hEval_Rzrg3, hEval_Rzrg4, hEval_Rzrg5, hEval_Rzrg6, hEval_Rzrg7]
lemma hEval_D6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PD6 = ID6 s q t := by
  show MvPolynomial.eval (v3Int s q t) (((PRz - (PFz * PQz)) - PRzr)) = (((IRz s q t - (IFz s q t * IQz s q t)) - IRzr s q t))
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_mul, hEval_Rz, hEval_Fz, hEval_Qz, hEval_Rzr]
lemma D6_hev_qm24 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-24) t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qm23 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-23) t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qm22 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-22) t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qm21 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-21) t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qm20 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-20) t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qp20 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 20 t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qp21 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 21 t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qp22 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 22 t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qp23 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 23 t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

lemma D6_hev_qp24 : ∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 24 t) PD6 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_D6] <;> decide

theorem solution :
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-24) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-23) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-22) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-21) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-20) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 20 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 21 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 22 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 23 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 24 t) PD6 = 0) := by
  exact ⟨D6_hev_qm24, D6_hev_qm23, D6_hev_qm22, D6_hev_qm21, D6_hev_qm20, D6_hev_qp20, D6_hev_qp21, D6_hev_qp22, D6_hev_qp23, D6_hev_qp24⟩
