-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:55:00.911546+00:00
-- url     : https://prove2.me/submissions/1e0df1e2-006b-40a2-8ddf-5623aacac43e

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Theorems.hex_33.hex_69.Thm_LateralTheory_DivDb_ConjugateIdempotents_right_p
import Theorems.hex_33.hex_4e.Thm_LateralTheory_DivDb_ConjugateIdempotents_left_q
import Theorems.hex_e9.hex_73.Thm_LateralTheory_DivDb_ConjugateIdempotents_fin_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution (A : Subalgebra C (Mat C N)) (p q : Fin n → Mat C N) (hp : Sys p) (hpc : Corner A p)
    (hq : Sys q) (hqc : Corner A q) (hA : NoNil A) (j k : Fin n) (a : Mat C N) (ha : a ∈ A)
    (h : q j * a * p k ≠ 0) : Iso A (q j) (p k) := by
  have hpi := hp.1.idem k
  have hqi := hq.1.idem j
  have hαA : q j * a * p k ∈ A := A.mul_mem (A.mul_mem (hqc.1 j) ha) (hpc.1 k)
  have hα : q j * (q j * a * p k) * p k = q j * a * p k := by
    simp only [← mul_assoc, hqi.eq]; rw [mul_assoc _ (p k), hpi.eq]
  obtain ⟨a', ha', h'⟩ : ∃ a' ∈ A, p k * a' * (q j * a * p k) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    apply hA _ hαA
    intro b hb
    refine ⟨2, ?_⟩
    rw [pow_two]
    have : b * (q j * a * p k) * (b * (q j * a * p k)) = b * q j * a * (p k * b * (q j * a * p k)) := by
      simp only [mul_assoc]
    rw [this, hc b hb, mul_zero]
  obtain ⟨c, hc⟩ := hpc.2 (a' * q j * a) (A.mul_mem (A.mul_mem ha' (hqc.1 j)) ha) k
  have hpa : p k * a' * (q j * a * p k) = c • p k := by
    rw [← hc]; simp only [mul_assoc]
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hpa; exact h' hpa
  set α := q j * a * p k with hαdef
  set β := c⁻¹ • (p k * a' * q j) with hβdef
  have hβA : β ∈ A := A.smul_mem (A.mul_mem (A.mul_mem (hpc.1 k) ha') (hqc.1 j)) _
  have hβ : p k * β * q j = β := by
    simp only [hβdef, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hpi.eq]
    rw [mul_assoc _ (q j), hqi.eq]
  have hβα : β * α = p k := by
    have : β * α = c⁻¹ • (p k * a' * α) := by
      simp only [hβdef, smul_mul_assoc, hαdef, mul_assoc, ← mul_assoc (q j) (q j), hqi.eq]
    rw [this, hpa, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨α, hαA, β, hβA, ?_, hβα, hα, hβ⟩
  refine fin_step hpi hqi (hq.2 j) hα hβα ?_ h
  obtain ⟨d, hd⟩ := hqc.2 (α * β) (A.mul_mem hαA hβA) j
  refine ⟨d, ?_⟩
  rw [← hd]
  calc α * β = (q j * α) * (β * q j) := by rw [left_q hqi hα, right_p hqi hβ]
    _ = _ := by simp only [mul_assoc]
end LateralTheory.DivDb.ConjugateIdempotents
