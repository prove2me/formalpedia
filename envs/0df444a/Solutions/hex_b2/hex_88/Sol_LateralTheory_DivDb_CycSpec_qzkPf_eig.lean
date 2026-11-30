-- Prove2me | solution 1 for LateralTheory.DivDb.CycSpec_qzkPf.eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:58.605133+00:00
-- url     : https://prove2.me/submissions/993aa633-2d5b-4989-8702-07758884b196

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.CycSpec_qzkPf
theorem _root_.solution [IsAlgClosed C] (A P : Mat C N) (hP : P * P = P) (hP0 : P ≠ 0) (hA : A * P = P * A) :
    ∃ (β : C) (v : Fin N → C), v ≠ 0 ∧ P *ᵥ v = v ∧ A *ᵥ v = β • v := by
  let W := LinearMap.range (Matrix.toLin' P)
  have hW : ∀ x ∈ W, Matrix.toLin' A x ∈ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA]⟩
  haveI : Nontrivial W := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro h
    apply hP0
    have h2 := LinearMap.range_eq_bot.mp h
    exact Matrix.toLin'.injective (by rw [h2, map_zero])
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' A).restrict hW)
  obtain ⟨x, hx⟩ := hβ.exists_hasEigenvector
  refine ⟨β, x.1, ?_, ?_, ?_⟩
  · intro h; exact hx.2 (Subtype.ext h)
  · obtain ⟨u, hu⟩ := x.2
    rw [← hu]; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP]
  · have h3 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx.1)
    simpa [LinearMap.restrict_apply, Matrix.toLin'_apply] using h3
end LateralTheory.DivDb.CycSpec_qzkPf
