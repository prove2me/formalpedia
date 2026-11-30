-- Prove2me | solution 1 for Auto.lintegral_periodization_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:46.041204+00:00
-- url     : https://prove2.me/submissions/0ec5935c-15b5-419b-a0d3-d4f6110ff3a6

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution {G : ℝ → ℂ} (hG : Measurable G) :
    ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖∑' n : ℤ, G (θ + n)‖ₑ ≤ ∫⁻ y, ‖G y‖ₑ := by
  have hmeas : ∀ n : ℤ, AEMeasurable (fun θ : ℝ ↦ ‖G (θ + n)‖ₑ)
      (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    fun n ↦ ((hG.comp (measurable_add_const _)).enorm).aemeasurable
  have htrans : ∀ n : ℤ, (∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖G (θ + n)‖ₑ)
      = ∫⁻ y in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), ‖G y‖ₑ := by
    intro n
    have hmp : MeasureTheory.MeasurePreserving (fun θ : ℝ ↦ θ + (n : ℝ)) volume volume :=
      measurePreserving_add_right volume (n : ℝ)
    have himg : (fun θ : ℝ ↦ θ + (n : ℝ)) ⁻¹' Set.Ioc ((n : ℝ)) ((n : ℝ) + 1)
        = Set.Ioc (0:ℝ) 1 := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    have hkey := hmp.setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (n : ℝ)) (fun y ↦ ‖G y‖ₑ)
      (Set.Ioc ((n : ℝ)) ((n : ℝ) + 1))
    rw [himg] at hkey
    exact hkey
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℤ ↦ Set.Ioc ((n : ℝ)) ((n : ℝ) + 1))) :=
    Set.pairwise_disjoint_Ioc_intCast ℝ
  calc ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖∑' n : ℤ, G (θ + n)‖ₑ
      ≤ ∫⁻ θ in Set.Ioc (0:ℝ) 1, ∑' n : ℤ, ‖G (θ + n)‖ₑ :=
        lintegral_mono fun θ ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' n : ℤ, ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖G (θ + n)‖ₑ := lintegral_tsum hmeas
    _ = ∑' n : ℤ, ∫⁻ y in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), ‖G y‖ₑ := tsum_congr htrans
    _ = ∫⁻ y in ⋃ n : ℤ, Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), ‖G y‖ₑ :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj _).symm
    _ = ∫⁻ y, ‖G y‖ₑ := by
        rw [_root_.iUnion_Ioc_intCast ℝ, Measure.restrict_univ]
end Auto
