-- Prove2me | solution 1 for GlobalTheory.T.curvature_sum_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:05:54.274906+00:00
-- url     : https://prove2.me/submissions/44c7ee53-6e75-49f9-b3c3-6970eb9a0e8c

import Mathlib
import Definitions.hex_42.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSections
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSectionsStatement
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_TorsionForm_OneVec_curv_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g m : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin m → E) {b : E}, b ∈ B → ∀ {ι : Type} (s : Finset ι) (G : ι → (Fin g → ℂ) → Ext (m + m + g)), (∀ i, ContDiff ℝ ∞ (G i)) → ∀ (u : ℝ) (z : Fin g → ℂ), curv τ h β b u (fun y => ∑ i ∈ s, G i y) z = ∑ i ∈ s, curv τ h β b u (G i) z := by
  first | exact @GlobalTheory.TorsionForm.OneVec.curv_sum | exact GlobalTheory.TorsionForm.OneVec.curv_sum | (intros; apply GlobalTheory.TorsionForm.OneVec.curv_sum <;> assumption)
end _root_.GlobalTheory.T
