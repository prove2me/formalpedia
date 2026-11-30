-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_phi_signed_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:10:22.377967+00:00
-- url     : https://prove2.me/submissions/030c22cc-8f59-44f7-bd7a-2dd61c82c001

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_48.hex_69.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_signed_invariant
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (Q Qdual : Point d → Point d), SignedLpSymmetry p Q Qdual →
      ∀ x, (repairKernel p d).phi (Q x) = (repairKernel p d).phi x := by
  intro Q Qdual hsym x
  exact lowerKernelPhi_signed_invariant hp
    (by linarith [two_lt_kernelR0 hp hd] : kernelR0 p d ≠ 0) hsym x
end V7.Stage5AboveTwoLowerS5A2Envelope
