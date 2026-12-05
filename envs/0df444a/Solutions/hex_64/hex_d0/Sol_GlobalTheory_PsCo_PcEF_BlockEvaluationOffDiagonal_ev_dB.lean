-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.ev_dB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:41:54.452203+00:00
-- url     : https://prove2.me/submissions/f518fae0-1cf4-487c-b984-cc337e3e5725

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_11.hex_06.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_det_bM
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
theorem solution {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) : ev k (dB ε) = k.det := by
  exact det_bM hk
