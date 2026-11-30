-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.superconn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:43.636094+00:00
-- url     : https://prove2.me/submissions/0f0d6f32-879a-4f37-9200-971d52f2ad14

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Theorems.hex_7d.hex_f7.Thm_GlobalTheory_TorsionForm_CurvExt_superconn_zero
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    {ι : Type} (s : Finset ι) {F : ι → Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) P) :
    superconn τ h β u (fun Q => ∑ k ∈ s, F k Q) P = ∑ k ∈ s, superconn τ h β u (F k) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using superconn_zero τ h β u P
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [superconn_add τ h β u (hF a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun k hk => hF k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]
end GlobalTheory.TorsionForm.CurvExt
