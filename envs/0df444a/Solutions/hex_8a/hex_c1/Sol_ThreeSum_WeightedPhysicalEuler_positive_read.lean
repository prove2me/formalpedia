-- Prove2me | solution 1 for ThreeSum.WeightedPhysicalEuler.positive_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:13:01.257426+00:00
-- url     : https://prove2.me/submissions/26671348-7723-40de-8ace-3265ba8fe1a4

import Definitions.hex_a8.hex_80.Def_Submission_Weighted_EulerMetadata
import Definitions.hex_a3.hex_8b.Def_Submission_ThreeSum_LightTernaryEulerMemo
import Definitions.hex_9e.hex_cd.Def_Submission_ThreeSum_TernaryPartialEuler
import Definitions.hex_4c.hex_b9.Def_Submission_Weighted_PhysicalEuler
import Theorems.hex_f1.hex_1b.Thm_ThreeSum_WeightedPhysicalEuler_ordinal_spec
import Theorems.hex_54.hex_39.Thm_ThreeSum_WeightedPhysicalEuler_physical_bank
import Theorems.hex_09.hex_1a.Thm_ThreeSum_WeightedPhysicalEuler_physical_near
import Theorems.hex_7a.hex_3d.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_bank
import Theorems.hex_42.hex_0a.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_near

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedPhysicalEuler
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
open ThreeSum.WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 3000000
namespace ThreeSum.WeightedPhysicalEuler
theorem _root_.solution {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv+nb≤nv)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ i : Fin N, T<cacheCost (predecessor R i) → ∃ j<nn, nearWords j=predecessor R i)
    (i : Fin N) (hi : 0<(R i).val) :
    physicalWord bankWords nearWords bv nv (rowKey R bankWords nearWords nb nn T bv nv i.val)=
      predecessor R i := by
  by_cases hr : cacheCost (predecessor R i)≤T
  · rw [rowKey_bank R bankWords nearWords i hi hr]
    obtain ⟨hj,he⟩ := ordinal_spec (hbank _ hr)
    rw [physical_bank bankWords nearWords hsep hj,he]
  · rw [rowKey_near R bankWords nearWords i hi (by omega)]
    rw [physical_near]
    exact (ordinal_spec (hnear i (by omega))).2
end ThreeSum.WeightedPhysicalEuler
