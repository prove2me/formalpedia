-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.exists_mul_star_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:56:51.35784+00:00
-- url     : https://prove2.me/submissions/b59807f4-a518-4861-9e66-aadecc1a6ec5

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_FiniteOrders_exists_mul_star_eq_of_norm_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
private theorem mem_ker_normHom (z : Kˣ) : z ∈ (normHom K).ker ↔ (z : K) * star (z : K) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; simp [normHom]
private theorem mem_ker_quotHom (z : Kˣ) : z ∈ (quotHom K).ker ↔ star (z : K) = z := by
  rw [MonoidHom.mem_ker]
  change z / star z = 1 ↔ _
  rw [div_eq_one, Units.ext_iff, Units.coe_star, eq_comm]
private theorem range_quotHom (hs : ∃ a : K, star a ≠ a) :
    (quotHom K).range = (normHom K).ker := by
  ext u
  rw [mem_ker_normHom]
  constructor
  · rintro ⟨z, rfl⟩
    have h1 : (z : K) ≠ 0 := z.ne_zero
    have h2 : star (z : K) ≠ 0 := star_ne_zero.2 h1
    simp only [quotHom, MonoidHom.mk'_apply, Units.val_div_eq_div_val, Units.coe_star, star_div₀,
      star_star]
    field_simp
  · intro hu
    obtain ⟨z, hz, h⟩ := exists_mul_star_eq_of_norm_eq_one hs hu
    refine ⟨Units.mk0 z hz, Units.ext ?_⟩
    have h2 : star z ≠ 0 := star_ne_zero.2 hz
    simp only [quotHom, MonoidHom.mk'_apply, Units.val_div_eq_div_val, Units.coe_star,
      Units.val_mk0]
    rw [div_eq_iff h2, h]
private theorem card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]
private theorem range_normHom [Finite K] (hs : ∃ a : K, star a ≠ a) :
    (normHom K).range = (quotHom K).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨z, rfl⟩
    rw [mem_ker_quotHom]
    simp [normHom, mul_comm]
  · have h1 := card_ker_mul_card_range (normHom K)
    have h2 := card_ker_mul_card_range (quotHom K)
    rw [range_quotHom hs, ← h1, mul_comm] at h2
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h2).le
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end
universe u
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] (hs : ∃ a : K, star a ≠ a) {c : K} (hc : star c = c) :
    ∃ t : K, t * star t = c := by
  by_cases h0 : c = 0
  · exact ⟨0, by simp [h0]⟩
  have : Units.mk0 c h0 ∈ (normHom K).range := by
    rw [range_normHom hs, mem_ker_quotHom]; exact hc
  obtain ⟨t, ht⟩ := this
  exact ⟨t, by simpa [normHom] using congrArg Units.val ht⟩
end GlobalTheory.FiniteOrders
