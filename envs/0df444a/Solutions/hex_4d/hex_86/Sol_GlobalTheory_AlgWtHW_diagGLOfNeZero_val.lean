-- Prove2me | solution 1 for GlobalTheory.AlgWtHW.diagGLOfNeZero_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:21:53.332818+00:00
-- url     : https://prove2.me/submissions/16998d66-95d1-429e-a3ee-5f6c092a7031

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoCharOfMulPolyDivPowStatement
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurentStatement
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentMonomialOfMultiplicativeStatement
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightOfPolyRepGLComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW
namespace GlobalTheory.AlgWtHW
theorem _root_.solution {n : ℕ} (d : Fin n → ℂ) (h : ∀ i, d i ≠ 0) :
    (diagGLOfNeZero d h).val = diagonal d := rfl
end GlobalTheory.AlgWtHW
