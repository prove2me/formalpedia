-- Prove2me | solution 1 for GlobalTheory.FrameB.thU_yMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:50.390005+00:00
-- url     : https://prove2.me/submissions/0d8e8d11-3d2d-4dfa-80b4-9df1eafb935b

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
namespace GlobalTheory.FrameB
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (yMat X Kc j v s).map (thU X Kc j U) = yMat X Kc j v s := by
  refine Matrix.ext fun b t => ?_
  rw [Matrix.map_apply]
  show thU X Kc j U (MvPolynomial.C _) = _
  unfold thU
  rw [MvPolynomial.aeval_C]
  rfl
end GlobalTheory.FrameB
