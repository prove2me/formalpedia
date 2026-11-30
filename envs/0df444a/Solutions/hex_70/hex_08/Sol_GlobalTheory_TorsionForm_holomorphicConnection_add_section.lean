-- Prove2me | solution 1 for GlobalTheory.TorsionForm.holomorphicConnection_add_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:51.851351+00:00
-- url     : https://prove2.me/submissions/70724f2a-b2aa-4690-9567-30307b3ba504

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Theorems.hex_7b.hex_8f.Thm_GlobalTheory_TorsionForm_dz_add_vector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {s₁ s₂ : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm
theorem _root_.solution (h : Pt E g → ℝ) (h₁ : DifferentiableAt ℝ s₁ P) (h₂ : DifferentiableAt ℝ s₂ P)
    (v : Pt E g) :
    pointDifference (n := n) h (fun Q => s₁ Q + s₂ Q) P v = pointDifference h s₁ P v + pointDifference h s₂ P v := by
  unfold pointDifference
  rw [dz_add_vector h₁ h₂, smul_add]
  abel
end GlobalTheory.TorsionForm
