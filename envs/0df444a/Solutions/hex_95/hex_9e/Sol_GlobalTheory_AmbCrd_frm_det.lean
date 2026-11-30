-- Prove2me | solution 1 for GlobalTheory.AmbCrd.frm_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:50:12.444559+00:00
-- url     : https://prove2.me/submissions/e2f6a22d-7799-4877-a4a3-74031e41ee67

import Mathlib
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.AmbCrd
open Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.AmbCrd
theorem _root_.solution {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K) : IsUnit (frm H v).det := by
  unfold frm
  split_ifs with h
  · exact (frameOfSpec _ _ h).1
  · simp
end GlobalTheory.AmbCrd
