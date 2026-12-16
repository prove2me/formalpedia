-- Prove2me | solution 1 for GlobalTheory.FrameB.vOf_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:48.917489+00:00
-- url     : https://prove2.me/submissions/a55c65d2-aaa2-42fb-b98d-134882dda62e

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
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
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j)) (b b' : Fin (NN X.G.P.m X.t (j + 1))) :
    VOf Kc fd c j La' ⟨v, (s, a, b)⟩ ⟨v, (s, a', b')⟩ = if a = a' then uV Kc fd c j La' v s b b' else 0 := by
  unfold VOf uV mk mAt
  by_cases ha : a = a'
  · subst ha
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
    by_cases ho : IsOddPos s
    · rw [if_pos ho, if_pos ho]
      rfl
    · rw [if_neg ho, if_neg ho]
      rfl
  · rw [if_neg (fun h => ha h.2.symm), if_neg ha]
end GlobalTheory.FrameB
