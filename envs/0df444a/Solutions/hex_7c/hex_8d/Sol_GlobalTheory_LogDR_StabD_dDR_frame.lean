-- Prove2me | solution 1 for GlobalTheory.LogDR.StabD.dDR_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:33.620824+00:00
-- url     : https://prove2.me/submissions/35a6b3f2-4f32-4bee-ac53-548e1094211b

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_be.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormsDifferentialClosed
import Theorems.hex_46.hex_da.Thm_GlobalTheory_LogDR_StabD_dDR_dlog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabD
variable {K : Type} [Field K]
namespace GlobalTheory.LogDR.StabD
theorem _root_.solution {n : ℕ} (x : Fin n → Kˣ) (J : Finset (Fin n)) (i : Fin n) :
    CechDR.dDR ℤ K (CechDR.ι1 (frame x J i)) = 0 := by
  unfold frame
  split_ifs
  · exact dDR_dlog _
  · exact CechDR.dDR_D _
end GlobalTheory.LogDR.StabD
