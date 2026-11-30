-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isDualLat_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:54:31.795911+00:00
-- url     : https://prove2.me/submissions/ce8b6bb1-c3e4-45d7-be73-aebc332a315d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chartMon_mul_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {u : Ω} (hu : u ≠ 0) {a : K → ℤ} {A B}
    (hA : IsLine o x u a A) (hB : IsLine o x u⁻¹ (-a) B) :
    IsDualLat o x (LinearMap.mul Ω Ω) A B := by
  refine ⟨⟨fun w w' h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩, fun s hs w => ?_⟩
  have key : (u * chartMon x s a) * (u⁻¹ * chartMon x s (-a)) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hu, chartMon_mul_neg hs, one_mul]
  rw [hB s hs]
  constructor
  · rintro ⟨r, hr, rfl⟩ v hv
    obtain ⟨r', hr', rfl⟩ := (hA s hs _).1 hv
    rw [LinearMap.mul_apply', mul_mul_mul_comm, key, mul_one]
    exact mul_mem hr' hr
  · intro h
    refine ⟨_, h _ ((hA s hs _).2 ⟨1, one_mem _, rfl⟩), ?_⟩
    rw [LinearMap.mul_apply', one_mul, mul_right_comm, key, one_mul]
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
