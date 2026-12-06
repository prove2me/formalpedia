-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.ev_dB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:12.971748+00:00
-- url     : https://prove2.me/submissions/cd92933c-ff9a-4e7e-91dc-f59639f64ee8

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
namespace GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
theorem _root_.solution {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) : ev k (dB ε) = k.det := det_bM hk
end GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
