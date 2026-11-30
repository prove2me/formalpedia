-- Prove2me | solution 1 for GlobalTheory.ThLift.exists_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:09.406013+00:00
-- url     : https://prove2.me/submissions/752d9339-43d4-4c14-ab1e-a36c85f792ec

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_cf.hex_1f.Thm_GlobalTheory_ThLift_fix_of_pow_eq_one
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution {Ω K Γ : Type} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] [Group Γ]
    (ρ : Γ →* (K ≃ₐ[Ω] K)) (σ : K ≃ₐ[Ω] K) {m : ℕ} (hm : Odd m) {f k : K} (hf : f ≠ 0)
    (hh : ∀ γ : Γ, ∃ h : K, (∀ γ' : Γ, σ (ρ γ' h) = ρ γ' (σ h)) ∧ ρ γ f = f * h ^ m)
    (hc : ∀ γ : Γ, σ (ρ γ f) = ρ γ (σ f)) (hk : σ f * f = k ^ m) :
    ∃ c : Γ → K, (∀ γ, c γ ≠ 0) ∧ (∀ γ γ', c (γ * γ') = ρ γ (c γ') * c γ) ∧ (∀ γ, ρ γ f = f * c γ ^ m) ∧
      ∀ γ, ρ γ f = f → ρ γ k = k → c γ = 1 := by
  choose h hσh hfh using hh
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hσf : σ f ≠ 0 := (map_ne_zero _).2 hf
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hk
    exact mul_ne_zero hσf hf hk
  have hρk : ∀ γ, ρ γ k ≠ 0 := fun γ => (map_ne_zero _).2 hk0
  have h0 : ∀ γ, h γ ≠ 0 := by
    intro γ e
    have := hfh γ
    rw [e, zero_pow hm0, mul_zero] at this
    exact (map_ne_zero _).2 hf this
  have hσ0 : ∀ γ, σ (h γ) ≠ 0 := fun γ => (map_ne_zero _).2 (h0 γ)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Γ → K, ∀ γ, ζ γ = σ (h γ) * h γ * k / ρ γ k := ⟨_, fun _ => rfl⟩
  have hζ0 : ∀ γ, ζ γ ≠ 0 := fun γ => by
    rw [hζ]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (hσ0 γ) (h0 γ)) hk0) (hρk γ)
  have hζm : ∀ γ, ζ γ ^ m = 1 := by
    intro γ
    have e1 : ρ γ k ^ m = σ f * σ (h γ) ^ m * (f * h γ ^ m) := by
      rw [← map_pow, ← hk, map_mul, ← hc, hfh, map_mul, map_pow]
    rw [hζ, div_pow, e1, mul_pow, mul_pow, ← hk, div_eq_one_iff_eq]
    · ring
    · exact mul_ne_zero (mul_ne_zero hσf (pow_ne_zero _ (hσ0 γ))) (mul_ne_zero hf (pow_ne_zero _ (h0 γ)))
  obtain ⟨e, he⟩ := hm
  refine ⟨fun γ => h γ / ζ γ ^ (e + 1), fun γ => div_ne_zero (h0 γ) (pow_ne_zero _ (hζ0 γ)), fun γ γ' => ?_,
    fun γ => ?_, fun γ hγf hγk => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a : K, h (γ * γ') = a * (ρ γ (h γ') * h γ) :=
      ⟨h (γ * γ') / (ρ γ (h γ') * h γ), (div_mul_cancel₀ _ (mul_ne_zero ((map_ne_zero _).2 (h0 γ')) (h0 γ))).symm⟩
    have hρh : ρ γ (h γ') ≠ 0 := (map_ne_zero _).2 (h0 γ')
    have ham : a ^ m = 1 := by
      have e1 := hfh (γ * γ')
      rw [map_mul, AlgEquiv.mul_apply, hfh γ', map_mul, hfh γ, map_pow, ha, mul_pow, mul_pow] at e1
      have e2 : f * (ρ γ (h γ') ^ m * h γ ^ m) * a ^ m = f * (ρ γ (h γ') ^ m * h γ ^ m) * 1 := by
        linear_combination -e1
      exact mul_left_cancel₀ (mul_ne_zero hf (mul_ne_zero (pow_ne_zero _ hρh) (pow_ne_zero _ (h0 γ)))) e2
    have hρζ : ρ γ (ζ γ') = ζ γ' := fix_of_pow_eq_one hm0 (hζm γ') _
    have hσa : σ a = a := fix_of_pow_eq_one hm0 ham _
    have e3 : ζ (γ * γ') = a ^ 2 * (ζ γ' * ζ γ) := by
      rw [← hρζ, hζ, hζ, hζ, ha]
      simp only [map_mul, map_div₀, AlgEquiv.mul_apply, hσa, hσh]
      have := hρk γ
      have : ρ γ (ρ γ' k) ≠ 0 := (map_ne_zero _).2 (hρk γ')
      field_simp
    have e4 : (a ^ 2) ^ (e + 1) = a := by
      rw [← pow_mul, show 2 * (e + 1) = m + 1 by omega, pow_succ, ham, one_mul]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hm0] at ham
      exact zero_ne_one ham
    simp only [map_div₀, map_pow, hρζ]
    rw [e3, mul_pow, e4, ha, mul_pow]
    have := hζ0 γ
    have := hζ0 γ'
    field_simp
  · rw [div_pow, ← pow_mul, mul_comm (e + 1), pow_mul, hζm, one_pow, div_one, hfh]
  · have e1 : h γ ^ m = 1 := by
      have := hfh γ
      rw [hγf] at this
      exact (mul_left_cancel₀ hf (this.symm.trans (mul_one f).symm))
    have e2 : ζ γ = h γ ^ 2 := by
      rw [hζ, hγk, fix_of_pow_eq_one hm0 e1, mul_div_assoc, div_self hk0, mul_one, sq]
    show h γ / ζ γ ^ (e + 1) = 1
    rw [e2, ← pow_mul, show 2 * (e + 1) = m + 1 by omega, pow_succ, e1, one_mul, div_self (h0 γ)]
end GlobalTheory.ThLift
