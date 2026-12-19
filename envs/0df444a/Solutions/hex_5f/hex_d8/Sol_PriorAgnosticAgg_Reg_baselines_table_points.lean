-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_baselines_table_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:48:57.722664+00:00
-- url     : https://prove2.me/submissions/a4ff13db-940b-4c12-a255-14ccfd6e116f

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_81.hex_02.Thm_PriorAgnosticAgg_binRegret_average_prior_ge
import Theorems.hex_72.hex_b8.Thm_PriorAgnosticAgg_binRegret_kong08_ge
import Theorems.hex_1c.hex_61.Thm_PriorAgnosticAgg_binRegret_heuristic_prior_ge
import Theorems.hex_7e.hex_e6.Thm_PriorAgnosticAgg_binRegret_average_prior_known_ge
import Theorems.hex_fa.hex_76.Thm_PriorAgnosticAgg_binRegret_heuristic_prior_known_ge
import Theorems.hex_44.hex_5f.Thm_PriorAgnosticAgg_binRegret_simple_avg_instance

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma Reg_ge_of_binRegret' (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (θ₁ θ₂ : ℝ)
    (hθ : IsStatePair θ₁ θ₂)
    (hP : ∀ I : Instance.{u}, (I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals) → P I)
    (lam u₁ v₁ u₂ v₂ c : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1)
    (hc : c ≤ binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂) : ((c : ℝ) : EReal) ≤ Reg.{u} f P := by
  refine le_trans (EReal.coe_le_coe_iff.2 hc)
    (le_trans (binRegret_le_Reg_two f θ₁ θ₂ hθ lam u₁ v₁ u₂ v₂ hl hu₁ hv₁ hu₂ hv₂) ?_)
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : P J) =>
    ((regret f J : ℝ) : EReal)) I (hP I hI)

theorem Reg_baselines_table_points :
    ((1 / 16 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2)
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((3106 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) ∧
    (((3028 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) ∧
    (((32 : ℝ) / 1000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    (((2599 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((2498 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have h01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have known : ∀ I : Instance.{u}, (I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals) →
      (I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := fun I h => ⟨h.1, h.2.1, h.2.2.1⟩
  have unk : ∀ (a b : ℝ) (I : Instance.{u}), (I.IsCI ∧ I.θ₁ = a ∧ I.θ₂ = b ∧ I.TwoSignals) →
      I.IsCI := fun _ _ I h => h.1
  have kp : IsStatePair 0 1 := ⟨le_refl _, zero_le_one, le_refl _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Reg_ge_of_binRegret' _ _ 0 1 kp known _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ h01 h11
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ binRegret_simple_avg_instance.symm.le
  · exact Reg_ge_of_binRegret' _ _ (9/40) 1 ⟨by norm_num, by norm_num, le_refl _⟩ (unk _ _)
      _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h11 ⟨by norm_num, by norm_num⟩ h01
      binRegret_average_prior_ge
  · exact Reg_ge_of_binRegret' _ _ (19/100) 1 ⟨by norm_num, by norm_num, le_refl _⟩ (unk _ _)
      _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h11 ⟨by norm_num, by norm_num⟩ h01
      binRegret_heuristic_prior_ge
  · exact Reg_ge_of_binRegret' _ _ (1/4) 1 ⟨by norm_num, by norm_num, le_refl _⟩ (unk _ _)
      _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h11 ⟨by norm_num, by norm_num⟩ h11
      binRegret_kong08_ge
  · exact Reg_ge_of_binRegret' _ _ 0 1 kp known _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ h01
      ⟨by norm_num, by norm_num⟩ h11 h11 binRegret_average_prior_known_ge
  · exact Reg_ge_of_binRegret' _ _ 0 1 kp known _ _ _ _ _ _ ⟨by norm_num, by norm_num⟩ h01
      ⟨by norm_num, by norm_num⟩ h11 h11 binRegret_heuristic_prior_known_ge

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ((1 / 16 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2)
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((3106 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) ∧
    (((3028 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) ∧
    (((32 : ℝ) / 1000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    (((2599 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((2498 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  PriorAgnosticAgg.Reg_baselines_table_points
