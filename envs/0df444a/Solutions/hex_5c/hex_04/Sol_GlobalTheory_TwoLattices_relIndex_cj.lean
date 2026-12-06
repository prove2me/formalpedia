-- Prove2me | solution 1 for GlobalTheory.TwoLattices.relIndex_cj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:55.656784+00:00
-- url     : https://prove2.me/submissions/337073e0-5931-4959-a66b-d3dac54f84a3

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
namespace GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
end GlobalTheory.TwoLattices
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
theorem solution {K : Subgroup G} (h : ∀ x, (cj K x).relIndex K ≠ 0) (x : G) : K.relIndex (cj K x) ≠ 0 := by
  have := h x⁻¹
  rw [cj, Subgroup.relIndex_comap] at this
  convert this using 2
  ext κ
  rw [mem_cj]
  exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, by rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk⟩
