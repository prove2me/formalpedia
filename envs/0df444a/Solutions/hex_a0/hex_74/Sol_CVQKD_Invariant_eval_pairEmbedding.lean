-- Prove2me | solution 1 for CVQKD.Invariant.eval_pairEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:12.158298+00:00
-- url     : https://prove2.me/submissions/2ffbed43-29c2-4916-8842-a885748893d4

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem solution (n : ℕ) (C D : Columns n) (p : MvPolynomial PairIndex ℂ) :
    eval (configuration n C D) (pairEmbedding n p) =
      eval (fun ij => (C.transpose * D) ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pairEmbedding]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    simp only [map_mul, hp]
    congr 1
    simp [pairEmbedding, pairPolynomial, configuration, Matrix.mul_apply,
      Matrix.transpose_apply]
