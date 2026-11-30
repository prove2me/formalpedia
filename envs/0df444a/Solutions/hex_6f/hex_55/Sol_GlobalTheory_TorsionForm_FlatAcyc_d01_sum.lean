-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.d01_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:52:51.336121+00:00
-- url     : https://prove2.me/submissions/b8189064-8058-431a-8d65-293a38c2442c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {ι : Type} (s : Finset ι) {F : ι → V → Ext m} {P : V}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) (v : V) :
    d01 (fun Q => ∑ i ∈ s, F i Q) P v = ∑ i ∈ s, d01 (F i) P v := by
  simp only [d01, fderiv_fun_sum hF, ContinuousLinearMap.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
end GlobalTheory.TorsionForm.FlatAcyc
