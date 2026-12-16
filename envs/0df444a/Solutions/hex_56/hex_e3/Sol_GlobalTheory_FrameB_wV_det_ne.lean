-- Prove2me | solution 1 for GlobalTheory.FrameB.wV_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:55.094435+00:00
-- url     : https://prove2.me/submissions/ff1883fb-69a2-478f-a15c-a79f5b5d25d4

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_77.hex_72.Thm_GlobalTheory_FrameB_mk_det_ne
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
variable {Kc fd c j La'} (hF : ∀ v, IsUnit (fd.frM (j + 1) La' v).det) (hc : c ≠ 0)
include hF
include hc
namespace GlobalTheory.FrameB
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) : (wV Kc fd c j La' v s).det ≠ 0 := by
  unfold wV
  split_ifs
  · exact mk_det_ne hF v s
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) (mk_det_ne hF v s)
end GlobalTheory.FrameB
