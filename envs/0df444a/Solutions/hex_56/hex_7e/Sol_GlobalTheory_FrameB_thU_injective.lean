-- Prove2me | solution 1 for GlobalTheory.FrameB.thU_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:43:35.426996+00:00
-- url     : https://prove2.me/submissions/9514eea3-e02f-4389-a6cd-f148290f394d

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_FrameB_thU_comp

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
theorem _root_.solution (hU : ∀ v s, IsUnit (U v s).det) : Function.Injective (thU X Kc j U) := by
  intro P Q hPQ
  have := congrArg (thU X Kc j (fun v s => (U v s)⁻¹)) hPQ
  rwa [thU_comp _ (fun v s => Matrix.nonsing_inv_mul _ (hU v s)), thU_comp _ (fun v s => Matrix.nonsing_inv_mul _ (hU v s))] at this
end GlobalTheory.FrameB
