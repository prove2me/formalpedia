-- Prove2me | solution 1 for DynPrincipalAgent.HJB.girsanov_quit_bound_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:19.695677+00:00
-- url     : https://prove2.me/submissions/38767752-4b98-4719-9b84-941dd85a9f1e

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_48.hex_e1.Thm_DynPrincipalAgent_HJB_girsanov_exp_opt

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61d

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Pointwise splitting used for the quit bound. -/
lemma split_point {σ ρ T : ℝ≥0} (hσρ : σ ≤ ρ) (hρT : ρ ≤ T) {κ Λ : ℝ} (hκ : 0 < κ) :
    (1 : ℝ≥0∞) ≤ (if ρ = T then 1 else 0) +
      (if ρ < T ∧ Λ * ((ρ : ℝ) - σ) ≤ κ / 2 then 1 else 0) +
      ENNReal.ofReal (2 * Λ / κ) * ((ρ : ℝ≥0∞) - σ) := by
  by_cases h1 : ρ = T
  · simp [h1]
  have hlt : ρ < T := lt_of_le_of_ne hρT h1
  by_cases h2 : Λ * ((ρ : ℝ) - σ) ≤ κ / 2
  · simp only [hlt, h2, and_self, if_true]; exact le_add_right le_add_self
  refine le_add_left ?_
  have hc : ((ρ : ℝ≥0∞) - σ) = ENNReal.ofReal ((ρ : ℝ) - σ) := by
    rw [← ENNReal.coe_sub, ENNReal.ofReal, ← NNReal.coe_sub hσρ, Real.toNNReal_coe]
  have hs : (0 : ℝ) ≤ (ρ : ℝ) - σ := sub_nonneg.2 (by exact_mod_cast hσρ)
  have hΛ : 0 < Λ := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hs
    linarith
  rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.one_le_ofReal]
  rw [not_le] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

theorem quit_abs (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s}))
    (κ Λ : ℝ) (hκ : 0 < κ) (hl : 0 ≤ l)
    (hdrop : ∀ ω ∈ A, ρ ω < T → J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω ≤ -κ + Λ * ((ρ ω : ℝ) - σ ω)) :
    S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A ≤
      S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))
        (A ∩ {ω | ρ ω = T}) +
      ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
        S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A +
      ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω)
        ∂(S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ≥0∞, D = fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Ω → ℝ≥0∞, E = fun ω => ENNReal.ofReal (Real.exp
      (-l * (J (ρ ω) ω - J (σ ω) ω) + l * ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω)) :=
    ⟨_, rfl⟩
  have hopt : ∫⁻ ω in A, D ω * E ω ∂S.P ≤ ∫⁻ ω in A, D ω ∂S.P := by
    have h := DynPrincipalAgent.HJB.girsanov_exp_opt S t T ht α Z g I J Ka Kz l hKa hKz hα hZ
      hI hJ hJc hg hgi hgp σ ρ htσ hσρ hρT hσm hρm A hA
    rw [hD, hE]; exact h
  rw [← hD]
  set P := S.P with hP
  set Q := P.withDensity D with hQ
  have hle : ∀ s, S.filt t s ≤ mΩ := fun s => (S.filt t).le s
  have hσmeas : Measurable σ := measurable_of_Iic fun x => hle x _ (hσm x)
  have hρmeas : Measurable ρ := measurable_of_Iic fun x => hle x _ (hρm x)
  have hAm : MeasurableSet A := by
    have h := hle T _ (hA T)
    have : A ∩ {ω | σ ω ≤ T} = A := inter_eq_left.2 fun ω _ => (hσρ ω).trans (hρT ω)
    rwa [this] at h
  have hTm : MeasurableSet {ω | ρ ω = T} := measurableSet_eq_fun hρmeas measurable_const
  have hBm : MeasurableSet {ω | ρ ω < T ∧ Λ * ((ρ ω : ℝ) - σ ω) ≤ κ / 2} :=
    (measurableSet_lt hρmeas measurable_const).inter (measurableSet_le
      (measurable_const.mul ((hρmeas.coe_nnreal_real).sub
        (hσmeas.coe_nnreal_real))) measurable_const)
  set B := {ω | ρ ω < T ∧ Λ * ((ρ ω : ℝ) - σ ω) ≤ κ / 2} with hB
  set C := {ω | ρ ω = T} with hC
  have hdm : Measurable fun ω => ((ρ ω : ℝ≥0∞) - σ ω) :=
    (hρmeas.coe_nnreal_ennreal).sub
      (hσmeas.coe_nnreal_ennreal)
  -- step 1: pointwise splitting
  have h1 : Q A ≤ Q (A ∩ C) + Q (A ∩ B) + ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω) ∂Q := by
    have hsplit : ∫⁻ ω in A, (1 : ℝ≥0∞) ∂Q ≤ ∫⁻ ω in A, (C.indicator 1 ω + B.indicator 1 ω +
        ENNReal.ofReal (2 * Λ / κ) * ((ρ ω : ℝ≥0∞) - σ ω)) ∂Q := by
      refine lintegral_mono fun ω => ?_
      have := split_point (hσρ ω) (hρT ω) (Λ := Λ) hκ
      simpa [Set.indicator, hB, hC] using this
    rw [lintegral_add_left' (f := fun ω => C.indicator 1 ω + B.indicator 1 ω)
        (((measurable_one.indicator hTm).add (measurable_one.indicator hBm)).aemeasurable),
      lintegral_add_left' (f := fun ω => C.indicator 1 ω)
        ((measurable_one.indicator hTm).aemeasurable),
      lintegral_const_mul _ hdm, lintegral_indicator_one hTm, lintegral_indicator_one hBm,
      setLIntegral_const, one_mul, Measure.restrict_apply hTm, Measure.restrict_apply hBm,
      inter_comm C, inter_comm B] at hsplit
    exact hsplit
  -- step 2: the exponential bound on B
  have hEB : ∀ ω ∈ A ∩ B, ENNReal.ofReal (Real.exp (l * κ / 2)) ≤ E ω := by
    rintro ω ⟨hωA, hωρ, hωΛ⟩
    rw [hE]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h := hdrop ω hωA hωρ
    nlinarith [mul_nonneg hl (by linarith : (0 : ℝ) ≤ -(J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω) - κ / 2)]
  have h2 : ENNReal.ofReal (Real.exp (l * κ / 2)) * Q (A ∩ B) ≤ Q A := by
    rw [hQ, withDensity_apply _ (hAm.inter hBm), withDensity_apply _ hAm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp (l * κ / 2)) * D ω ∂P
        ≤ ∫⁻ ω in A ∩ B, D ω * E ω ∂P := by
          refine setLIntegral_mono' (hAm.inter hBm) fun ω hω => ?_
          rw [mul_comm]; gcongr; exact hEB ω hω
      _ ≤ ∫⁻ ω in A, D ω * E ω ∂P := lintegral_mono_set inter_subset_left
      _ ≤ ∫⁻ ω in A, D ω ∂P := hopt
  have h3 : Q (A ∩ B) ≤ ENNReal.ofReal (Real.exp (-(l * κ / 2))) * Q A := by
    calc Q (A ∩ B) = ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
          (ENNReal.ofReal (Real.exp (l * κ / 2)) * Q (A ∩ B)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  calc Q A ≤ Q (A ∩ C) + Q (A ∩ B) + ENNReal.ofReal (2 * Λ / κ) *
        ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω) ∂Q := h1
    _ ≤ _ := by gcongr

theorem quit_abs_ae (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s}))
    (κ Λ : ℝ) (hκ : 0 < κ) (hl : 0 ≤ l)
    (hdrop : ∀ᵐ ω ∂S.P, ω ∈ A → ρ ω < T → J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω ≤ -κ + Λ * ((ρ ω : ℝ) - σ ω)) :
    S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A ≤
      S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))
        (A ∩ {ω | ρ ω = T}) +
      ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
        S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A +
      ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω)
        ∂(S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ≥0∞, D = fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Ω → ℝ≥0∞, E = fun ω => ENNReal.ofReal (Real.exp
      (-l * (J (ρ ω) ω - J (σ ω) ω) + l * ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω)) :=
    ⟨_, rfl⟩
  have hopt : ∫⁻ ω in A, D ω * E ω ∂S.P ≤ ∫⁻ ω in A, D ω ∂S.P := by
    have h := DynPrincipalAgent.HJB.girsanov_exp_opt S t T ht α Z g I J Ka Kz l hKa hKz hα hZ
      hI hJ hJc hg hgi hgp σ ρ htσ hσρ hρT hσm hρm A hA
    rw [hD, hE]; exact h
  rw [← hD]
  set P := S.P with hP
  set Q := P.withDensity D with hQ
  have hle : ∀ s, S.filt t s ≤ mΩ := fun s => (S.filt t).le s
  have hσmeas : Measurable σ := measurable_of_Iic fun x => hle x _ (hσm x)
  have hρmeas : Measurable ρ := measurable_of_Iic fun x => hle x _ (hρm x)
  have hAm : MeasurableSet A := by
    have h := hle T _ (hA T)
    have : A ∩ {ω | σ ω ≤ T} = A := inter_eq_left.2 fun ω _ => (hσρ ω).trans (hρT ω)
    rwa [this] at h
  have hTm : MeasurableSet {ω | ρ ω = T} := measurableSet_eq_fun hρmeas measurable_const
  have hBm : MeasurableSet {ω | ρ ω < T ∧ Λ * ((ρ ω : ℝ) - σ ω) ≤ κ / 2} :=
    (measurableSet_lt hρmeas measurable_const).inter (measurableSet_le
      (measurable_const.mul ((hρmeas.coe_nnreal_real).sub
        (hσmeas.coe_nnreal_real))) measurable_const)
  set B := {ω | ρ ω < T ∧ Λ * ((ρ ω : ℝ) - σ ω) ≤ κ / 2} with hB
  set C := {ω | ρ ω = T} with hC
  have hdm : Measurable fun ω => ((ρ ω : ℝ≥0∞) - σ ω) :=
    (hρmeas.coe_nnreal_ennreal).sub
      (hσmeas.coe_nnreal_ennreal)
  -- step 1: pointwise splitting
  have h1 : Q A ≤ Q (A ∩ C) + Q (A ∩ B) + ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω) ∂Q := by
    have hsplit : ∫⁻ ω in A, (1 : ℝ≥0∞) ∂Q ≤ ∫⁻ ω in A, (C.indicator 1 ω + B.indicator 1 ω +
        ENNReal.ofReal (2 * Λ / κ) * ((ρ ω : ℝ≥0∞) - σ ω)) ∂Q := by
      refine lintegral_mono fun ω => ?_
      have := split_point (hσρ ω) (hρT ω) (Λ := Λ) hκ
      simpa [Set.indicator, hB, hC] using this
    rw [lintegral_add_left' (f := fun ω => C.indicator 1 ω + B.indicator 1 ω)
        (((measurable_one.indicator hTm).add (measurable_one.indicator hBm)).aemeasurable),
      lintegral_add_left' (f := fun ω => C.indicator 1 ω)
        ((measurable_one.indicator hTm).aemeasurable),
      lintegral_const_mul _ hdm, lintegral_indicator_one hTm, lintegral_indicator_one hBm,
      setLIntegral_const, one_mul, Measure.restrict_apply hTm, Measure.restrict_apply hBm,
      inter_comm C, inter_comm B] at hsplit
    exact hsplit
  -- step 2: the exponential bound on B
  have hEB : ∀ᵐ ω ∂P, ω ∈ A ∩ B → ENNReal.ofReal (Real.exp (l * κ / 2)) ≤ E ω := by
    filter_upwards [hdrop] with ω hdω
    rintro ⟨hωA, hωρ, hωΛ⟩
    rw [hE]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h := hdω hωA hωρ
    nlinarith [mul_nonneg hl (by linarith : (0 : ℝ) ≤ -(J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω) - κ / 2)]
  have h2 : ENNReal.ofReal (Real.exp (l * κ / 2)) * Q (A ∩ B) ≤ Q A := by
    rw [hQ, withDensity_apply _ (hAm.inter hBm), withDensity_apply _ hAm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp (l * κ / 2)) * D ω ∂P
        ≤ ∫⁻ ω in A ∩ B, D ω * E ω ∂P := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hAm.inter hBm)).2 ?_)
          filter_upwards [hEB] with ω hω hmem
          rw [mul_comm]; gcongr; exact hω hmem
      _ ≤ ∫⁻ ω in A, D ω * E ω ∂P := lintegral_mono_set inter_subset_left
      _ ≤ ∫⁻ ω in A, D ω ∂P := hopt
  have h3 : Q (A ∩ B) ≤ ENNReal.ofReal (Real.exp (-(l * κ / 2))) * Q A := by
    calc Q (A ∩ B) = ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
          (ENNReal.ofReal (Real.exp (l * κ / 2)) * Q (A ∩ B)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  calc Q A ≤ Q (A ∩ C) + Q (A ∩ B) + ENNReal.ofReal (2 * Λ / κ) *
        ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω) ∂Q := h1
    _ ≤ _ := by gcongr

end Q61d
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s}))
    (κ Λ : ℝ) (hκ : 0 < κ) (hl : 0 ≤ l)
    (hdrop : ∀ᵐ ω ∂S.P, ω ∈ A → ρ ω < T → J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω ≤ -κ + Λ * ((ρ ω : ℝ) - σ ω)) :
    S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A ≤
      S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))
        (A ∩ {ω | ρ ω = T}) +
      ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
        S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A +
      ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω)
        ∂(S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))) :=
  DynPrincipalAgent.HJB.Q61d.quit_abs_ae S t T ht α Z g I J Ka Kz l hKa hKz hα hZ hI hJ hJc hg hgi hgp σ ρ htσ hσρ hρT hσm hρm A hA κ Λ hκ hl hdrop
