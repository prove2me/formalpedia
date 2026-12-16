-- Prove2me | solution 1 for GlobalTheory.FrameB.trSub_vOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:43:38.957801+00:00
-- url     : https://prove2.me/submissions/6a369851-fc2a-4a7c-99c0-fa9710285081

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_84.hex_db.Thm_GlobalTheory_FrameB_aeval_linT_eq
import Theorems.hex_7a.hex_0b.Thm_GlobalTheory_FrameB_vOf_blk
import Theorems.hex_15.hex_f8.Thm_GlobalTheory_FrameB_vOf_off
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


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
open Formalism.L2.KerInert.SecondKernelHermitian
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7} (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
  (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Kc) (j : ℕ) (La' : X.Lt (j + 1))
namespace GlobalTheory.FrameB
theorem _root_.solution : trSub X Kc j (VOf Kc fd c j La') = thU X Kc j (uV Kc fd c j La') :=
  aeval_linT_eq _ _ (vOf_blk Kc fd c j La') (vOf_off Kc fd c j La')
end GlobalTheory.FrameB
