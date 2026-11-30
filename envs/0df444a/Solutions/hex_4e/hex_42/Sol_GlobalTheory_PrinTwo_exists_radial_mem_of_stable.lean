-- Prove2me | solution 1 for GlobalTheory.PrinTwo.exists_radial_mem_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:46.063938+00:00
-- url     : https://prove2.me/submissions/1501d0b2-5e07-4b09-92ee-54bce4397797

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
import Theorems.hex_e4.hex_e1.Thm_GlobalTheory_PrinTwo_finite_dilF
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) →
    (∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W) → ∀ Φ ∈ W, Φ ≠ 0 → GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsCS Φ →
    ∃ R ∈ W, GlobalTheory.PrinTwo.IsLC R ∧ GlobalTheory.PrinTwo.IsCS R ∧ R 0 ≠ 0 ∧
      ∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x := by
  intro k _ _ _ _ W htr hdil Φ hΦW hΦ0 hLC hCS
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Φ x₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hΦ0 (funext h)
  obtain ⟨r, hr⟩ := hLC
  obtain ⟨R₀, hR₀⟩ := hCS
  set Ψ : k → ℂ := fun x => Φ (x + x₀) with hΨ
  have hΨW : Ψ ∈ W := htr Φ hΦW x₀
  have hΨ0 : Ψ 0 ≠ 0 := by simpa [Ψ] using hx₀
  have hΨLC : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Ψ (x + y) = Ψ x := by
    intro x y hy
    simp only [Ψ]
    rw [add_right_comm]
    exact hr _ _ hy
  have hx₀R : valuation k x₀ ≤ valuation k (R₀ : k) := by
    by_contra h
    push_neg at h
    exact hx₀ (hR₀ _ h)
  have hΨCS : ∀ x : k, valuation k (R₀ : k) < valuation k x → Ψ x = 0 := by
    intro x hx
    apply hR₀
    rw [Valuation.map_add_eq_of_lt_left (valuation k) (lt_of_le_of_lt hx₀R hx)]
    exact hx
  have hS := finite_dilF r R₀ hΨLC hΨCS
  set T := hS.toFinset with hT
  have hmemT : ∀ ψ ∈ T, ∃ z : k, valuation k z = 1 ∧ dilF Ψ z = ψ := by
    intro ψ hψ
    rw [hT, Set.Finite.mem_toFinset] at hψ
    exact hψ
  have happ : ∀ x : k, (∑ ψ ∈ T, ψ) x = ∑ ψ ∈ T, ψ x := fun x => Finset.sum_apply x T fun ψ => ψ
  refine ⟨∑ ψ ∈ T, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem W fun ψ hψ => ?_
    obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, map_zero] at hz
      exact zero_ne_one hz
    show (fun x => Ψ (z * x)) ∈ W
    simpa using hdil Ψ hΨW (Units.mk0 z hz0)
  · refine ⟨r, fun x y hy => ?_⟩
    rw [happ, happ]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
    simp only [dilF]
    rw [mul_add, hΨLC]
    simpa [map_mul, hz] using hy
  · refine ⟨R₀, fun x hx => ?_⟩
    rw [happ]
    refine Finset.sum_eq_zero fun ψ hψ => ?_
    obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
    simp only [dilF]
    apply hΨCS
    simpa [map_mul, hz] using hx
  · rw [happ]
    have h1 : ∀ ψ ∈ T, ψ 0 = Ψ 0 := by
      intro ψ hψ
      obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
      simp [dilF]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero ?_ hΨ0
    have hne : T.Nonempty := ⟨dilF Ψ 1, by rw [hT, Set.Finite.mem_toFinset]; exact ⟨1, by simp, rfl⟩⟩
    exact_mod_cast hne.card_pos.ne'
  · intro u x hu
    rw [happ, happ]
    refine Finset.sum_nbij' (fun ψ => fun y => ψ ((u : k) * y)) (fun ψ => fun y => ψ (((u⁻¹ : kˣ) : k) * y))
      ?_ ?_ ?_ ?_ ?_
    · intro ψ hψ
      obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
      rw [hT, Set.Finite.mem_toFinset]
      refine ⟨z * u, by simp [map_mul, hz, hu], ?_⟩
      funext y
      simp [dilF, mul_assoc]
    · intro ψ hψ
      obtain ⟨z, hz, rfl⟩ := hmemT ψ hψ
      rw [hT, Set.Finite.mem_toFinset]
      have hu' : valuation k (((u⁻¹ : kˣ) : k)) = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
      refine ⟨z * ((u⁻¹ : kˣ) : k), by
        show valuation k (z * ((u⁻¹ : kˣ) : k)) = 1
        rw [map_mul, hz, hu', mul_one], ?_⟩
      funext y
      simp [dilF, mul_assoc]
    · intro ψ _
      funext y
      simp [← mul_assoc]
    · intro ψ _
      funext y
      simp [← mul_assoc]
    · intro ψ _
      rfl
end GlobalTheory.PrinTwo
