-- Prove2me | solution 4 for GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.evB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:22:14.250494+00:00
-- url     : https://prove2.me/submissions/ffcb0a09-0436-4291-a8ec-af0d8cf5a51e

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (k : Mat n) (x : blockAlg ε) : evB ε k x = ev k (x : Poly n) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Poly; first | rfl | simp_all | ring | omega | grind | aesop)
