-- Prove2me | solution 1 for GroundTheory.LocalField.forall_trace_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:03.083901+00:00
-- url     : https://prove2.me/submissions/29ac60aa-377a-4119-a6e6-71325773f0c9

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_9f.hex_16.Thm_GroundTheory_LocalField_mem_valBall_ord_iff
import Theorems.hex_2b.hex_32.Thm_GroundTheory_LocalField_differentIdeal_eq_maximalIdeal_pow
import Theorems.hex_06.hex_cc.Thm_GroundTheory_LocalField_ord_pow
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open scoped nonZeroDivisors
attribute [local instance high] FaithfulSMul.to_isTorsionFree
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
namespace GroundTheory.LocalField
theorem _root_.solution (x : L) :
    (∀ z : 𝒪[L], Algebra.trace K L (x * z) ∈ 𝒪[K]) ↔
      x ∈ valBall L (-(differentExponent K L : ℤ)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖ0 : (ϖ : L) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hD : ((differentIdeal 𝒪[K] 𝒪[L] : Ideal 𝒪[L]) : FractionalIdeal 𝒪[L]⁰ L) =
      FractionalIdeal.spanSingleton 𝒪[L]⁰ ((ϖ : L) ^ differentExponent K L) := by
    rw [differentIdeal_eq_maximalIdeal_pow, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hdual : FractionalIdeal.dual 𝒪[K] K (1 : FractionalIdeal 𝒪[L]⁰ L) =
      FractionalIdeal.spanSingleton 𝒪[L]⁰ ((ϖ : L) ^ differentExponent K L)⁻¹ := by
    rw [← FractionalIdeal.spanSingleton_inv, ← hD, coeIdeal_differentIdeal 𝒪[K] K L 𝒪[L], inv_inv]
  have hc0 : ((ϖ : L) ^ differentExponent K L)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hϖ0)
  have hc : ord ((ϖ : L) ^ differentExponent K L)⁻¹ = -(differentExponent K L : ℤ) := by
    rw [ord_inv (pow_ne_zero _ hϖ0), ord_pow hϖ0, ord_uniformizer hϖ, mul_one]
  have key : x ∈ FractionalIdeal.dual 𝒪[K] K (1 : FractionalIdeal 𝒪[L]⁰ L) ↔
      ∀ z : 𝒪[L], Algebra.trace K L (x * z) ∈ 𝒪[K] := by
    rw [FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal 𝒪[L]⁰ L) _ _ _)]
    constructor
    · intro h z
      obtain ⟨a, ha⟩ := h (z : L) (FractionalIdeal.mem_one_iff _ |>.mpr ⟨z, rfl⟩)
      rw [Algebra.traceForm_apply] at ha
      rw [← ha]
      exact a.2
    · intro h a ha
      obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      exact ⟨⟨_, h z⟩, by rw [Algebra.traceForm_apply]; rfl⟩
  rw [← key, hdual, FractionalIdeal.mem_spanSingleton, ← hc, mem_valBall_ord_iff hc0]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [Algebra.smul_def, mul_comm]; rfl⟩
end GroundTheory.LocalField
