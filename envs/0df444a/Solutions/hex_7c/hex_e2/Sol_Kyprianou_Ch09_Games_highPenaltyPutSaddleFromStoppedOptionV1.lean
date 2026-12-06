-- Prove2me | solution 1 for Kyprianou.Ch09.Games.highPenaltyPutSaddleFromStoppedOptionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:39:19.233817+00:00
-- url     : https://prove2.me/submissions/9bdd9069-13ef-43d7-9aa7-69a3c072db72

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1

set_option autoImplicit false
open MeasureTheory Set
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal

/-- The high-penalty branch follows from a one-player put candidate,
its stopped expected-value equality, and its premium upper bound.
The minimizer's never-cancel strategy uses the zero-terminal contract. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (K δ x : ℝ) (V : ℝ → ℝ) (τs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleStop F τs)
    (hV0 : 0 ≤ V x)
    (hVopt : optionValue P F X (putGain K) 0 x (fun _ => 0) = V x)
    (hK : 0 ≤ K)
    (hVupper : ∀ y : ℝ, V y ≤ putGain K y + δ)
    (hVC : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → V (x + X t w) = putGain K (x+X t w))
    (hBefore : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ → (∀ w, ρ w ≤ τs w) →
      Integrable (stoppedGain X V 0 x (fun _ => 0) ρ) P ∧
      (∫ w, stoppedGain X V 0 x (fun _ => 0) ρ w ∂P) = V x)
    (hPay : ∀ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ →
      Integrable (gameGain X (putGain K) (fun y => putGain K y + δ)
        0 x (fun _ => 0) (fun _ => δ) τs σ) P) :
    penalisedPutGame P F X K δ x = V x ∧
      PutGameSaddle P F X K δ x τs (fun _ => ⊤) := by
  let N : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have hN : AdmissibleStop F N := by intro t; simp [N]
  have hU (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
      (∫ w, gameGain X (putGain K) (fun y => putGain K y + δ)
        0 x (fun _ => 0) (fun _ => δ) τ N w ∂P) ≤ V x := by
    simp only [gameGain, N, le_top, if_true]
    rw [← hVopt]
    unfold optionValue
    refine le_csSup ⟨K, ?_⟩ ⟨τ,hτ,rfl⟩
    rintro r ⟨ρ,_,rfl⟩
    have h0 (w : Ω) : 0 ≤ stoppedGain X (putGain K) 0 x (fun _ => 0) ρ w := by
      cases ht : ρ w using WithTop.recTopCoe with
      | top => simp [stoppedGain,ht]
      | coe t => simp [stoppedGain,ht,putGain]
    have hk (w : Ω) : stoppedGain X (putGain K) 0 x (fun _ => 0) ρ w ≤ K := by
      cases ht : ρ w using WithTop.recTopCoe with
      | top => simpa [stoppedGain,ht] using hK
      | coe t => simpa [stoppedGain,ht,putGain,hK] using
          (sub_le_self K (Real.exp_nonneg (x+X t w)))
    simpa using integral_mono_of_nonneg (ae_of_all P h0) (integrable_const K) (ae_of_all P hk)
  have hL (σ : Ω → WithTop ℝ≥0) (hσ : AdmissibleStop F σ) :
      V x ≤ (∫ w, gameGain X (putGain K) (fun y => putGain K y + δ)
        0 x (fun _ => 0) (fun _ => δ) τs σ w ∂P) := by
    let ρ := fun w => min (τs w) (σ w)
    have hρ : AdmissibleStop F ρ :=
      (show IsStoppingTime F τs from hτs).min hσ
    obtain ⟨hi, hE⟩ := hBefore ρ hρ (fun w => min_le_left _ _)
    rw [← hE]
    refine integral_mono_ae hi (hPay σ hσ) (hVC.mono fun w hc => ?_)
    rcases le_or_gt (τs w) (σ w) with h|h
    · rw [gameGain, if_pos h]
      cases ht : τs w using WithTop.recTopCoe with
      | top =>
        have hs : σ w = ⊤ := top_unique (ht ▸ h)
        simp [stoppedGain, ρ, ht, hs]
      | coe t => simp [stoppedGain, ρ, min_eq_left h, ht, hc t ht]
    · rw [gameGain, if_neg (not_le_of_gt h)]
      cases ht : σ w using WithTop.recTopCoe with
      | top => exact (ne_top_of_lt h ht).elim
      | coe t => simpa [stoppedGain, ρ, min_eq_right h.le, ht] using hVupper (x+X t w)
  have h := gameValueFromBoundsV1 P F X (putGain K) (fun y => putGain K y+δ)
    0 x (V x) (fun _ => 0) (fun _ => δ) τs N hτs hN hV0 hU hL
  exact ⟨h.1, hτs, hN, (fun τ hτ => (h.2 τ N hτ hN).1),
    fun σ hσ => (h.2 τs σ hτs hσ).2⟩
