-- Prove2me | solution 1 for P2M_GlobalTheory_FrameB_thU_det_y__e83967a1b1ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:41:56.149483+00:00
-- url     : https://prove2.me/submissions/6c825e7f-4ffe-464f-bdd3-e338b2818afc

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_c5.hex_9d.Thm_GlobalTheory_FrameB_thU_det_y
import Theorems.hex_e7.hex_9b.Thm_GlobalTheory_FrameB_mapT_det_y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}
namespace GlobalTheory.FrameB
theorem _root_.solution (hW : ∀ v s, (W v s).det ≠ 0) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    thU X Kc j U (yMat X Kc j v s).det = cD X Kc j (W v s).det⁻¹ * mapT X Kc j W (yMat X Kc j v s).det := by
  rw [thU_det_y, mapT_det_y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hW v s), map_one, one_mul]
end GlobalTheory.FrameB
