-- Prove2me | solution 1 for GlobalTheory.LengthCokernelFinrank.length_eq_top_of_finrank_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:05.953882+00:00
-- url     : https://prove2.me/submissions/65ab7f7e-a9ad-4495-99f9-896185a207ed

import Mathlib
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthEqTopOfFinrankNeZero
import Theorems.hex_89.hex_90.Thm_GlobalTheory_LengthCokernelFinrank_length_self_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.LengthCokernelFinrank
open Module Submodule IsDiscreteValuationRing
variable {R : Type u_1} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {M : Type u_2} [AddCommGroup M] [Module R M]
namespace GlobalTheory.LengthCokernelFinrank
theorem _root_.solution [Module.Finite R M] (h : finrank R M ≠ 0) :
    Module.length R M = ⊤ := by
  have hnt : ¬ Module.IsTorsion R M := fun ht => h (Module.finrank_eq_zero_iff_isTorsion.mpr ht)
  have hx : ∃ x : M, ∀ a : R, a • x = 0 → a = 0 := by
    by_contra hc
    push Not at hc
    apply hnt
    intro x
    obtain ⟨a, ha, ha0⟩ := hc x
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ha⟩
  obtain ⟨x, hx⟩ := hx
  have hinj : Function.Injective (LinearMap.toSpanSingleton R M x) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hx a (by simpa using ha)
  have hle := Module.length_le_of_injective _ hinj
  rw [length_self_eq_top] at hle
  exact top_le_iff.mp hle
end GlobalTheory.LengthCokernelFinrank
