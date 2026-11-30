-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:06.85541+00:00
-- url     : https://prove2.me/submissions/d540dcb9-27e3-4348-80ee-c601fde81bcb

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
theorem _root_.solution {α : T → k} (hα : Submodule.span ℤ (Set.range α) = ⊤) : ∃ s, α s ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Submodule.span ℤ (Set.range α) ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; simp [h t])
  rw [hα, top_le_iff] at hle
  exact one_ne_zero ((Submodule.mem_bot ℤ).mp (hle ▸ Submodule.mem_top : (1 : k) ∈ (⊥ : Submodule ℤ k)))
end GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
