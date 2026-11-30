-- Prove2me | solution 1 for GroundTheory.LocalField.isTrivialOn_traceChar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:08.785233+00:00
-- url     : https://prove2.me/submissions/bc1d979c-b288-4db9-b0c0-43085f6981c1

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_9e.hex_8b.Thm_GroundTheory_LocalField_forall_trace_mul_mem_iff
import Theorems.hex_f6.hex_fa.Thm_GroundTheory_LocalField_traceChar_apply
import Theorems.hex_f6.hex_5a.Thm_GroundTheory_LocalField_trace_algebraMap_mul
import Theorems.hex_28.hex_7e.Thm_GroundTheory_LocalField_mem_valBall_algebraMap_mul
import Theorems.hex_3d.hex_ce.Thm_GroundTheory_LocalField_forall_integer_mul_eq_one_iff
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_ed.hex_73.Thm_GroundTheory_LocalField_ord_algebraMap
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer
import Theorems.hex_9e.hex_b1.Thm_GroundTheory_LocalField_ord_zpow
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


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
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
variable {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
variable [Algebra.IsSeparable K L]
namespace GroundTheory.LocalField
theorem _root_.solution (m : ℤ) :
    IsTrivialOn (traceChar L ψ) m ↔
      (ramificationIndex K L : ℤ) * addCharConductor ψ - differentExponent K L ≤ m := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨c, hcdef⟩ : ∃ c : K, c = (ϖ : K) ^ addCharConductor ψ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hcdef ▸ zpow_ne_zero _ hϖ0
  have hcK : ord c = addCharConductor ψ := by rw [hcdef, ord_zpow hϖ0, ord_uniformizer hϖ, mul_one]
  have hcL : ord (algebraMap K L c) = ramificationIndex K L * addCharConductor ψ := by
    rw [ord_algebraMap, hcK]
  have step1 : IsTrivialOn (traceChar L ψ) m ↔
      ∀ x ∈ valBall L m, Algebra.trace K L x ∈ valBall K (addCharConductor ψ) := by
    constructor
    · intro h x hx
      rw [← forall_integer_mul_eq_one_iff hψ hψ1]
      intro a ha
      rw [← trace_algebraMap_mul]
      exact h _ (mem_valBall_algebraMap_mul hx ha)
    · intro h x hx
      rw [traceChar_apply]
      exact isTrivialOn_addCharConductor hψ hψ1 _ (h x hx)
  rw [step1]
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
    have hπ0 : (π : L) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
    obtain ⟨w, hwdef⟩ : ∃ w : L,
        w = (π : L) ^ (m - ramificationIndex K L * addCharConductor ψ) := ⟨_, rfl⟩
    have hw0 : w ≠ 0 := hwdef ▸ zpow_ne_zero _ hπ0
    have hwk : ord w = m - ramificationIndex K L * addCharConductor ψ := by
      rw [hwdef, ord_zpow hπ0, ord_uniformizer hπ, mul_one]
    have hw : w ∈ valBall L (-(differentExponent K L : ℤ)) := by
      rw [← forall_trace_mul_mem_iff K]
      intro z
      have hx : algebraMap K L c * (w * z) ∈ valBall L m := by
        have h1 := mul_mem_valBall (mem_valBall_ord (x := algebraMap K L c))
          (mul_mem_valBall (mem_valBall_ord (x := w)) (mem_valBall_zero_iff.mpr z.2))
        rw [hcL, hwk] at h1
        convert h1 using 2
        ring
      have h2 := h _ hx
      rw [trace_algebraMap_mul] at h2
      have h3 := mul_mem_valBall (mem_valBall_ord (x := c⁻¹)) h2
      rw [ord_inv hc0, hcK, neg_add_cancel, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h3
      exact mem_valBall_zero_iff.mp h3
    rw [mem_valBall_iff_le_ord hw0, hwk] at hw
    linarith
  · intro hm x hx
    obtain ⟨w, hwdef⟩ : ∃ w : L, w = algebraMap K L c⁻¹ * x := ⟨_, rfl⟩
    have hw : w ∈ valBall L (-(differentExponent K L : ℤ)) := by
      have h1 := mul_mem_valBall (mem_valBall_ord (x := algebraMap K L c⁻¹)) hx
      rw [ord_algebraMap, ord_inv hc0, hcK] at h1
      rw [hwdef]
      exact valBall_antitone (by linarith) h1
    have h2 := (forall_trace_mul_mem_iff K w).mpr hw 1
    rw [OneMemClass.coe_one, mul_one] at h2
    have hx' : x = algebraMap K L c * w := by
      rw [hwdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    rw [hx', trace_algebraMap_mul]
    have := mul_mem_valBall (mem_valBall_ord (x := c)) (mem_valBall_zero_iff.mpr h2)
    rwa [hcK, add_zero] at this
end GroundTheory.LocalField
