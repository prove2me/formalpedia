-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_max_break
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:22.523135+00:00
-- url     : https://prove2.me/submissions/25d668e7-9e7d-4a5b-bee1-af286ea8fa83

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (hS : ∃ s ∈ S, 0 < s ∧ s < n) :
    ∃ r ∈ S, 0 < r ∧ r < n ∧
      ∀ s ∈ S, ∀ i j : Fin n, (i : ℕ) < s → s ≤ (j : ℕ) → s ≤ r := by
  classical
  set T := S.filter fun s => 0 < s ∧ s < n
  have hT : T.Nonempty := by
    obtain ⟨s, hs, h⟩ := hS
    exact ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩
  have hr := Finset.mem_filter.1 (T.max'_mem hT)
  refine ⟨T.max' hT, hr.1, hr.2.1, hr.2.2, fun s hs i j h1 h2 => ?_⟩
  refine T.le_max' s (Finset.mem_filter.2 ⟨hs, ?_, ?_⟩)
  · omega
  · have := j.2
    omega
end GroundTheory.Automorphic.AutomorphicForm
