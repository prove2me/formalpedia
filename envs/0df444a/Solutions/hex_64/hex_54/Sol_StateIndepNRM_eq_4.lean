-- Prove2me | solution 1 for StateIndepNRM.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:26:26.84348+00:00
-- url     : https://prove2.me/submissions/7aa053e6-5553-4c35-a7b2-cabe0172b100

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_8a.hex_e0.Thm_StateIndepNRM_eq_1

open MeasureTheory Set StateIndepNRM

private lemma revRate_zero {M N : ℕ} (I : Instance M N) (t : ℝ) : I.revRate t 0 = 0 := by
  unfold Instance.revRate
  simp [I.R_zero]

private lemma stockoutTime_mem_Icc {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (X : Fin N → ℝ → Ω → ℕ) (ω : Ω) :
    stockoutTime T l X ω ∈ Icc 0 T := by
  unfold stockoutTime
  set S : Set ℝ := {t ∈ Icc 0 T | ∃ n, fluidStock T l n ≤ X n t ω} ∪ {T}
  have hT_mem : T ∈ S := Or.inr rfl
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (⟨ht, _⟩ | rfl)
    · exact ht.1
    · exact hT.le
  refine ⟨le_csInf ⟨T, hT_mem⟩ ?_, csInf_le hbdd hT_mem⟩
  rintro t (⟨ht, _⟩ | rfl)
  · exact ht.1
  · exact hT.le

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P) :
    optimalRevenue I - mtsRevenue I l P 𝓕 X ≤ mtsDelta I l P X := by
  have hopt : optimalRevenue I ≤ detValue I l := (StateIndepNRM.eq_1 I l hl).2.2
  have hmts : mtsRevenue I l P 𝓕 X =
      ∫ ω, (∫ t in (0 : ℝ)..stockoutTime I.T l X ω, I.revRate t (l t)) ∂P := by
    unfold mtsRevenue revenue mtsPolicy
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    set τ : ℝ := stockoutTime I.T l X ω
    have hτ : τ ∈ Icc 0 I.T := stockoutTime_mem_Icc I.T_pos l X ω
    let f : ℝ → ℝ := fun t => I.revRate t (if t ≤ τ then l t else 0)
    have hf1_eq : EqOn f (fun t => I.revRate t (l t)) (Ioc 0 τ) := fun t ht => by
      simp [f, ht.2]
    have hf2_eq : EqOn f (fun _ => 0) (Ioc τ I.T) := fun t ht => by
      have hgt : ¬ t ≤ τ := not_le.mpr ht.1
      simp [f, hgt, revRate_zero]
    have hint_sub : IntervalIntegrable (fun t => I.revRate t (l t)) volume 0 τ :=
      hl.feasible.rev_integrable.mono_set (uIcc_subset_uIcc_left (by
        simpa [uIcc_of_le I.T_pos.le] using hτ))
    have hint1 : IntervalIntegrable f volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1] at hint_sub ⊢
      exact hint_sub.congr_fun hf1_eq.symm measurableSet_Ioc
    have hint2 : IntervalIntegrable f volume τ I.T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2]
      exact integrableOn_zero.congr_fun hf2_eq.symm measurableSet_Ioc
    change ∫ t in (0 : ℝ)..I.T, f t = ∫ t in (0 : ℝ)..τ, I.revRate t (l t)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have h1 : ∫ t in (0 : ℝ)..τ, f t = ∫ t in (0 : ℝ)..τ, I.revRate t (l t) := by
      rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
      exact setIntegral_congr_fun measurableSet_Ioc hf1_eq
    have h2 : ∫ t in τ..I.T, f t = 0 := by
      rw [intervalIntegral.integral_of_le hτ.2]
      rw [setIntegral_congr_fun measurableSet_Ioc hf2_eq, integral_zero]
    rw [h1, h2, add_zero]
  unfold mtsDelta
  linarith
