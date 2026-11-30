-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.sgn_insert_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:19.916982+00:00
-- url     : https://prove2.me/submissions/01606e19-435f-43ef-b1d0-6e794e2078ca

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Theorems.hex_e9.hex_43.Thm_GlobalTheory_TorsionForm_Odd_sgn_erase_of_mem
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution {m : ℕ} {i : Fin m} (k : Fin m) {S : Finset (Fin m)} (hi : i ∉ S) :
    sgn k (insert i S) = if i < k then -sgn k S else sgn k S := by
  have e := sgn_erase_of_mem k (Finset.mem_insert_self i S)
  rw [Finset.erase_insert hi] at e
  rw [e]
  split_ifs <;> simp
end GlobalTheory.TorsionForm.Odd
