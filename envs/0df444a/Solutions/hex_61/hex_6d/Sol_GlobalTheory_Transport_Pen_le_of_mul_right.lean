-- Prove2me | solution 1 for GlobalTheory.Transport.Pen.le_of_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:59:21.771696+00:00
-- url     : https://prove2.me/submissions/6ef3f62a-9123-47d8-874f-1e082cf6e84f

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_Transport_Pen_le_of_mul_left
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open Matrix
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {a b c : ℕ}
variable {v}
namespace GlobalTheory.Transport.Pen
theorem _root_.solution {A : Matrix (Fin b) (Fin b) k} {B : Matrix (Fin a) (Fin b) k} (h : Lt v (A - 1)) (h' : Le v (B * A)) :
    Le v B := by
  have := le_of_mul_left (v := v) (A := Aᵀ) (B := Bᵀ) (fun i j => by
    have := h j i
    rwa [Matrix.sub_apply, Matrix.one_apply, show (if j = i then (1 : k) else 0) = (1 : Matrix (Fin b) (Fin b) k) i j by
      rw [Matrix.one_apply]; exact if_congr eq_comm rfl rfl] at this) (fun i j => by
    rw [← Matrix.transpose_mul]; exact h' j i)
  exact fun i j => this j i
end GlobalTheory.Transport.Pen
