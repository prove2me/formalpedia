-- Prove2me | solution 1 for GlobalTheory.OffDiagUnitary.comm_Qm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:37.923178+00:00
-- url     : https://prove2.me/submissions/c19a2d34-0ae8-4aac-a49c-391a8448dce3

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalBlockSumSqNormBlockUnitaryInvariant
import Theorems.hex_3c.hex_ba.Thm_GlobalTheory_OffDiagUnitary_Qm_eq
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_OffDiagUnitary_comm_Pm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagUnitary
namespace GlobalTheory.OffDiagUnitary
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {a : Matrix (Fin n) (Fin n) ℂ}
    (h : a * Jm ε = Jm ε * a) : a * Qm ε = Qm ε * a := by
  rw [Qm_eq, Matrix.mul_sub, Matrix.sub_mul, comm_Pm h, Matrix.mul_one, Matrix.one_mul]
end GlobalTheory.OffDiagUnitary
