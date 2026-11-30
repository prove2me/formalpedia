-- Prove2me | solution 1 for GlobalTheory.TorsionForm.dz_add_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:53.068354+00:00
-- url     : https://prove2.me/submissions/74e80e2c-0976-482f-935b-62dcb3782856

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ} {s₁ s₂ : Pt E g → Ext m} {P : Pt E g}
namespace GlobalTheory.TorsionForm
theorem _root_.solution (h₁ : DifferentiableAt ℝ s₁ P) (h₂ : DifferentiableAt ℝ s₂ P) (v : Pt E g) :
    d10 (fun Q => s₁ Q + s₂ Q) P v = d10 s₁ P v + d10 s₂ P v := by
  unfold d10
  rw [fderiv_fun_add h₁ h₂]
  simp only [ContinuousLinearMap.add_apply, smul_add, smul_sub]
  abel
end GlobalTheory.TorsionForm
