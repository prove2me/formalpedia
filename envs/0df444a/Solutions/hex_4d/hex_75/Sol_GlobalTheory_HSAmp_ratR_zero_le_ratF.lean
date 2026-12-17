-- Prove2me | solution 1 for GlobalTheory.HSAmp.ratR_zero_le_ratF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:33.46594+00:00
-- url     : https://prove2.me/submissions/6d2ae7aa-4ffc-4e59-872f-02ec38e666dc

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootMapMinpolyIffExistsRingHomExtension
import Definitions.hex_82.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValues
import Theorems.hex_86.hex_77.Thm_GlobalTheory_HSAmp_ratR_zero_eq_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmp
variable {K : Type} [Field K] {D : ℕ}
namespace GlobalTheory.HSAmp
theorem _root_.solution (x : Fin (D + 1) → K) (h0 : x 0 ≠ 0) : ratR x 0 ≤ (ratF x).toSubring := by
  rw [ratR_zero_eq_closure x h0]
  exact Subring.closure_le.2 fun _ h => Subfield.subset_closure h
end GlobalTheory.HSAmp
