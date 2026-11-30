-- Prove2me | solution 1 for GlobalTheory.T.exists_squarefree_poly_distinct_zeros_on_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:11:59.215006+00:00
-- url     : https://prove2.me/submissions/a61acf4a-3683-4710-be62-28b31784a69b

import Mathlib
import Definitions.hex_29.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurve
import Definitions.hex_f1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurveStatement
import Theorems.hex_99.hex_ba.Thm_GlobalTheory_SquarefreeFibre_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (g : A) (s : ℕ), g ≠ 0 → ∃ (q : k[X]) (r : ℕ) (Q : Fin r → Ideal A), q.Monic ∧ q.natDegree = s ∧ (∀ i, (Q i).IsMaximal) ∧ Function.Injective Q ∧ (∀ i, g ∉ Q i) ∧ Ideal.span {algebraMap k[X] A q} = ∏ i, Q i := by
  first | exact @GlobalTheory.SquarefreeFibre.main | exact GlobalTheory.SquarefreeFibre.main | (intros; apply GlobalTheory.SquarefreeFibre.main <;> assumption)
end _root_.GlobalTheory.T
