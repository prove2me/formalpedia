-- Prove2me | solution 1 for GlobalTheory.PsiBasis.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:21.945797+00:00
-- url     : https://prove2.me/submissions/f8a689e0-21e7-4dda-be8d-5451be09cc3b

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Theorems.hex_74.hex_40.Thm_GlobalTheory_PsiBasis_comp_coeff
import Theorems.hex_70.hex_80.Thm_GlobalTheory_PsiBasis_p_pow
import Theorems.hex_a4.hex_34.Thm_GlobalTheory_PsiBasis_mem_iff
import Theorems.hex_ab.hex_5b.Thm_GlobalTheory_PsiBasis_comp_pow_mul
import Theorems.hex_ad.hex_98.Thm_GlobalTheory_PsiBasis_comp_one_add_pow_mul
import Theorems.hex_ea.hex_88.Thm_GlobalTheory_PsiBasis_existsUnique_decomp
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_PsiBasis_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
namespace GlobalTheory.PsiBasis
theorem _root_.solution : ∀ {k : Type} [Field k] (l : ℕ) (_ : 0 < l) (φ : k⸨X⸩ →+* k⸨X⸩), (∀ (x : k⸨X⸩) (m : ℤ), (φ x).coeff m = if (l : ℤ) ∣ m then x.coeff (m / l) else 0) → let p : k⸨X⸩ := HahnSeries.single 1 1; (∀ y : k⸨X⸩, ∃! x : Fin l → k⸨X⸩, y = ∑ j : Fin l, (1 + p) ^ j.val * φ (x j)) ∧ ∃ ψ : k⸨X⸩ →ₗ[k] k⸨X⸩, (∀ a, ψ (φ a) = a) ∧ (∀ (a) (j : ℕ), 0 < j → j < l → ψ ((1 + p) ^ j * φ a) = 0) ∧ ∀ s : ℤ, ψ '' {x | ∃ b : k⟦X⟧, x = p ^ s * (b : k⸨X⸩)} = {x | ∃ b : k⟦X⟧, x = p ^ (s / l) * (b : k⸨X⸩)} := by
  intro k _ l hl φ hφ p
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hpow : ∀ j < l, ∀ a, psi l hl (p ^ j * φ a) = ((-1 : ℤ) ^ j) • a := by
    intro j hj a
    rw [psi_apply, Finset.sum_eq_single j]
    · congr 1
      exact (comp_pow_mul l hl φ hφ hj hj a).trans (if_pos rfl)
    · intro i hi hij
      have := (comp_pow_mul l hl φ hφ (Finset.mem_range.1 hi) hj a).trans (if_neg hij.symm)
      rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  refine ⟨existsUnique_decomp l hl φ hφ, psi l hl, fun a => ?_, fun a j hj0 hj => ?_, fun s => ?_⟩
  · simpa using hpow 0 hl a
  · rw [psi_apply]
    have : ∀ i ∈ Finset.range l, ((-1 : ℤ) ^ i) • comp l hl i ((1 + p) ^ j * φ a)
        = ((-1 : ℤ) ^ i * (j.choose i : ℤ)) • a := by
      intro i hi
      have := comp_one_add_pow_mul l hl φ hφ (Finset.mem_range.1 hi) hj a
      rw [this]
      rw [mul_smul, natCast_zsmul]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul,
      ← Finset.sum_subset (Finset.range_subset_range.2 (show j + 1 ≤ l from hj)),
      Int.alternating_sum_range_choose_of_ne hj0.ne', zero_smul]
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
    simp
  · have h0 := Int.emod_nonneg s hl'.ne'
    have h1 := Int.emod_lt_of_pos s hl'
    have h2 := Int.mul_ediv_add_emod s l
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq, p, mem_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ m hm
      rw [psi_apply, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : (i : ℤ) < l := by exact_mod_cast Finset.mem_range.1 hi
      have : (comp l hl i y).coeff m = 0 := by
        rw [comp_coeff]
        apply hy
        nlinarith
      rw [HahnSeries.coeff_smul, this, smul_zero]
    · intro hz
      refine ⟨p ^ (l - 1) * φ (((-1 : ℤ) ^ (l - 1)) • z), fun m hm => ?_, ?_⟩
      · rw [p_pow, HahnSeries.coeff_single_mul, one_mul, hφ]
        split_ifs with hd
        · obtain ⟨c, hc⟩ := hd
          rw [hc, Int.mul_ediv_cancel_left _ hl'.ne', HahnSeries.coeff_smul, hz, smul_zero]
          have : ((l - 1 : ℕ) : ℤ) = l - 1 := by omega
          rw [this] at hc
          nlinarith
        · rfl
      · rw [hpow _ (by omega), smul_smul, ← mul_pow]
        simp
end GlobalTheory.PsiBasis
