-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.IsTr.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:51.902214+00:00
-- url     : https://prove2.me/submissions/ea28b11a-3ab2-4f03-96e0-8642512e8f65

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}
namespace PositivityTheory.RgUd.Form.U.Shell
namespace IsTr
theorem _root_.solution [DecidableEq (Fin (m + 1) → k)] {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)} (hT : IsTr A H T) :
    IsTr A H (T.image Neg.neg) := by
  refine ⟨hT.1, hT.2.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact A.neg_mem (hT.2.2.1 s hs)
  · intro a ha
    obtain ⟨s, ⟨hs, hsH⟩, huniq⟩ := hT.2.2.2 (-a) (A.neg_mem ha)
    refine ⟨-s, ⟨Finset.mem_image_of_mem _ hs, ?_⟩, ?_⟩
    · have := H.neg_mem hsH
      convert this using 1
      abel
    · rintro t ⟨ht, htH⟩
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp ht
      have hH' : -a - s' ∈ H := by
        have := H.neg_mem htH
        convert this using 1
        abel
      rw [huniq s' ⟨hs', hH'⟩]
end IsTr
end PositivityTheory.RgUd.Form.U.Shell
