-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:24.382995+00:00
-- url     : https://prove2.me/submissions/7a570978-03e3-46c3-86ce-5f7b5e0d455c

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_ValCount_vord_mul
import Theorems.hex_b5.hex_0f.Thm_GlobalTheory_ValCount_vord_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) {ι : Type} (s : Finset ι) (x : ι → L) (hx : ∀ i ∈ s, x i ≠ 0) :
    vord V (∏ i ∈ s, x i) = ∑ i ∈ s, vord V (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vord_one V
  | insert a s ha ih =>
    have h : ∀ i ∈ s, x i ≠ 0 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      vord_mul V (hx a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.2 h), ih h]
end GlobalTheory.ValCount
