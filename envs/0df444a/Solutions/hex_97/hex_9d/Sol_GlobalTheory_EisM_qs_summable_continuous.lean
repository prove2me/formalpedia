-- Prove2me | solution 1 for GlobalTheory.EisM.qs_summable_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:23:17.252563+00:00
-- url     : https://prove2.me/submissions/f2c0e724-fdd8-4b47-a6dc-490473b02388

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuous
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_EisM_qterm_bound
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_EisM_qterm_summable_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution : ∀ a : ℕ → ℂ, PolyB a →
    (∀ τ : ℍ, Summable fun n : ℕ => ‖a n * cexp (2 * π * Complex.I * n * τ)‖) ∧ Continuous (qs a) := by
  intro a ⟨C, A, hC⟩
  refine ⟨fun τ => ?_, ?_⟩
  · exact (qterm_summable_bound (C := C) A τ.im_pos).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => qterm_bound hC n τ le_rfl)
  · rw [continuous_iff_continuousAt]
    intro τ₀
    have hy : 0 < τ₀.im / 2 := half_pos τ₀.im_pos
    have hopen : IsOpen {τ : ℍ | τ₀.im / 2 < τ.im} :=
      isOpen_lt continuous_const UpperHalfPlane.continuous_im
    have hmem : τ₀ ∈ {τ : ℍ | τ₀.im / 2 < τ.im} := by
      show τ₀.im / 2 < τ₀.im
      linarith [τ₀.im_pos]
    have hon : ContinuousOn (qs a) {τ : ℍ | τ₀.im / 2 < τ.im} := by
      unfold qs
      refine continuousOn_tsum (fun n => ?_) (qterm_summable_bound (C := C) A hy) ?_
      · apply Continuous.continuousOn
        fun_prop
      · intro n τ hτ
        exact qterm_bound hC n τ (le_of_lt hτ)
    exact hon.continuousAt (hopen.mem_nhds hmem)
end GlobalTheory.EisM
