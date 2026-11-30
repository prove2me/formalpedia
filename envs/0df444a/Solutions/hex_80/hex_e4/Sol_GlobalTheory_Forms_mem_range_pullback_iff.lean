-- Prove2me | solution 1 for GlobalTheory.Forms.mem_range_pullback_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:47.343728+00:00
-- url     : https://prove2.me/submissions/7cb68960-155a-4ee5-82f0-1bee1d903baa

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable (S : Type*) [Semiring S] {Y Y' Y'' : Type*} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup Y''] (A : Type*) [AddCommGroup A] [Module S A]
variable {S A}
namespace GlobalTheory.Forms
theorem _root_.solution {f : Y →ₗ[ℤ] Y'} (hf : Function.Surjective f) {b : Bil Y A}
    (hb : b ∈ symForms S Y A) :
    b ∈ LinearMap.range (pullback S A f) ↔ LinearMap.ker f ≤ LinearMap.ker b := by
  constructor
  · rintro ⟨c, rfl⟩ y hy
    rw [LinearMap.mem_ker] at hy ⊢
    ext y'
    simp [hy]
  · intro h
    obtain ⟨c, hc⟩ : ∃ c : Y' →ₗ[ℤ] Y →ₗ[ℤ] A, c ∘ₗ f = b :=
      ⟨(LinearMap.ker f).liftQ b h ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap, by
        ext y y'
        simp⟩
    have h' : LinearMap.ker f ≤ LinearMap.ker c.flip := by
      intro y hy
      rw [LinearMap.mem_ker]
      ext z
      obtain ⟨z, rfl⟩ := hf z
      have h1 : c (f z) y = b z y := congr($hc z y)
      have h2 : b y = 0 := h hy
      simp [h1, hb z y, h2]
    obtain ⟨d, hd⟩ : ∃ d : Y' →ₗ[ℤ] Y' →ₗ[ℤ] A, d ∘ₗ f = c.flip :=
      ⟨(LinearMap.ker f).liftQ c.flip h' ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap, by
        ext y y'
        simp⟩
    refine ⟨d.flip, ?_⟩
    ext y y'
    have h1 : d (f y') (f y) = c (f y) y' := congr($hd y' (f y))
    have h2 : c (f y) y' = b y y' := congr($hc y y')
    simp [h1, h2]
end GlobalTheory.Forms
