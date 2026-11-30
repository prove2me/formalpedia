-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:07.446819+00:00
-- url     : https://prove2.me/submissions/12634f61-03e5-4dad-9cd7-760b5a66b4a3

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_PrinTwo_Dilation_isOpen_ball
import Theorems.hex_60.hex_07.Thm_GlobalTheory_PrinTwo_Dilation_isCompact_ball
import Theorems.hex_75.hex_34.Thm_GlobalTheory_PrinTwo_Dilation_mem_ball_self
import Theorems.hex_3c.hex_7c.Thm_GlobalTheory_PrinTwo_Dilation_ball_subset_ball

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution (s t : kˣ) (hst : valuation k (s : k) ≤ valuation k (t : k)) :
    ∃ Q : Finset (Set k), (∀ B ∈ Q, ∃ c ∈ ball (0 : k) t, B = ball c s) ∧
      ball (0 : k) t = ⋃ B ∈ Q, B := by
  classical
  obtain ⟨T, hT⟩ := (isCompact_ball (0 : k) t).elim_finite_subcover
    (fun i : ball (0 : k) t => ball (i : k) s) (fun i => isOpen_ball _ _)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self x s⟩)
  refine ⟨T.image (fun i : ball (0 : k) t => ball (i : k) s), ?_, ?_⟩
  · intro B hB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    exact ⟨i, i.2, rfl⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.1 (hT hx)
      exact Set.mem_iUnion₂.2 ⟨ball (i : k) s, Finset.mem_image_of_mem _ hi, hx'⟩
    · refine Set.iUnion₂_subset fun B hB => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
      exact ball_subset_ball i.2 hst
end GlobalTheory.PrinTwo.Dilation
