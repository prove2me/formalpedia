-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.wedge_contr_self_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:57.14651+00:00
-- url     : https://prove2.me/submissions/229cfb54-3253-4394-b8b2-7575e3d69f02

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_8d.hex_78.Thm_GlobalTheory_TorsionForm_wedge_contr_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} (i : Fin m) (w : Ext m) (S : Finset (Fin m)) :
    wedge i (contr i w) S = if i ∈ S then w S else 0 := by
  have h := congrFun (wedge_contr_add i w) S
  simp only [Pi.add_apply] at h
  split_ifs with hi
  · have : contr i (wedge i w) S = 0 := by simp [contr, hi]
    rw [this, add_zero] at h; exact h
  · simp [wedge, hi]
end GlobalTheory.TorsionForm.FlatAcyc
