-- Prove2me | solution 1 for GlobalTheory.FrameB.frRel_vOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:16.466919+00:00
-- url     : https://prove2.me/submissions/c9600b5b-80b1-4d2e-90f3-fffa8b96f76b

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_23.hex_04.Thm_GlobalTheory_FrameB_mAt_inv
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
theorem _root_.solution : FrRel X Kc j (uV Kc fd c j La') (wV Kc fd c j La') (kV Kc fd c j La') := by
  intro v s
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · unfold uV wV
    rw [if_neg ho, if_neg ho]
  · unfold uV wV kV
    rw [if_pos ho, if_pos ho, if_pos ho, mAt_inv hF, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul,
      Matrix.transpose_transpose, smul_smul]
end GlobalTheory.FrameB
