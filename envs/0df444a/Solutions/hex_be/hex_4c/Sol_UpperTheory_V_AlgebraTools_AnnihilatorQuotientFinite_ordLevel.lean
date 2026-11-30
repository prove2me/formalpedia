-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:11.554895+00:00
-- url     : https://prove2.me/submissions/876561c6-a9b2-46df-8b1a-1cc4e92cbbe6

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {U : Module.End R M} {V : Module.End R N} (j : M →ₗ[R] N) (hj : ∀ x, j (U x) = V (j x)), Function.Injective j → LinearMap.range V ≤ LinearMap.range j → Function.Bijective (ordMap (A' := R) j hj) := by
  intro R _ M _ _ N _ _ U V j hj hi hr
  refine ⟨fun x y hxy => Subtype.ext (hi (congrArg Subtype.val hxy)), fun y => ?_⟩
  have h : ∀ n : ℕ, ∃ w, j ((U ^ n) w) = y := by
    intro n
    obtain ⟨z, hz⟩ := mem_ordPart.1 y.2 (n + 1)
    obtain ⟨w, hw⟩ := hr ⟨z, rfl⟩
    refine ⟨w, ?_⟩
    rw [pow_intertwine (A' := R) hj, hw, ← hz, pow_succ, Module.End.mul_apply]
  obtain ⟨x, hx⟩ := h 0
  simp only [pow_zero, Module.End.one_apply] at hx
  refine ⟨⟨x, mem_ordPart.2 fun n => ?_⟩, Subtype.ext hx⟩
  obtain ⟨w, hw⟩ := h n
  exact ⟨w, hi (hw.trans hx.symm)⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
