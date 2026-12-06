-- Prove2me | solution 1 for Kyprianou.Ch09.Games.lowPutSaddleFromStoppedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:21:40.509051+00:00
-- url     : https://prove2.me/submissions/e460df83-1871-4b84-a75c-6673c88b3258

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1

open MeasureTheory Set Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- Privately checked blueprint for the distinct game paying δ at double
infinity, not for the original terminal-zero game. The capped candidate
is verified directly with the shifted ordinary put's stopped expectations. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x C : ℝ) (U V : ℝ → ℝ)
    (τs σs : Ω → WithTop ℝ≥0) (hτs : AdmissibleStop F τs) (hσs : AdmissibleStop F σs)
    (hX0 : X 0 = fun _ => 0)
    (hδ : 0 ≤ δ) (hC : C ≤ δ)
    (hV : ∀ y, V y = max (C+U y) δ)
    (hLow : ∀ y, putGain K y ≤ V y)
    (hUp : ∀ y, V y ≤ putGain K y + δ)
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs w = ↑t → V (x+X t w) = putGain K (x+X t w))
    (hCancel : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t → V (x+X t w) = putGain K (x+X t w)+δ)
    (hBefore : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ → (∀ w, ρ w ≤ τs w) →
      (∫ w, stoppedGain X U 0 x (fun _ => 0) ρ w ∂P) = U x)
    (hUpper : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ →
      (∫ w, stoppedGain X U 0 x (fun _ => 0) ρ w ∂P) ≤ U x)
    (hInt : ∀ ρ : Ω → WithTop ℝ≥0, AdmissibleStop F ρ →
      Integrable (stoppedGain X U 0 x (fun _ => 0) ρ) P)
    (hGame : ∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
      Integrable (gameGain X (putGain K) (fun y => putGain K y+δ) 0 x
        (fun _ => δ) (fun _ => δ) τ σ) P)
    (hRun : ((∀ᵐ w ∂P, σs w ≠ ⊤) ∧
       (∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w →
         V (x+X t w) = C+U (x+X t w))) ∨
       ((∀ᵐ w ∂P, σs w = 0) ∧ V x = putGain K x+δ)) :
    let J := fun τ σ => ∫ w, gameGain X (putGain K) (fun y => putGain K y+δ) 0 x
      (fun _ => δ) (fun _ => δ) τ σ w ∂P
    putGameValue P F X K δ x (fun _ => δ) (fun _ => δ) = V x ∧
      (∀ τ σ, AdmissibleStop F τ → AdmissibleStop F σ →
        J τ σs ≤ J τs σs ∧ J τs σs ≤ J τs σ) := by
  intro J
  have hI (ρ : Ω → WithTop ℝ≥0) (hρ : AdmissibleStop F ρ) :
      (∫ w, C + stoppedGain X U 0 x (fun _ => 0) ρ w ∂P) =
        C + ∫ w, stoppedGain X U 0 x (fun _ => 0) ρ w ∂P := by
    rw [integral_add (f := fun _ : Ω => C) (integrable_const _) (hInt ρ hρ)]
    simp only [integral_const,probReal_univ,one_smul]
  have hVδ (y : ℝ) : δ ≤ V y := hV y ▸ le_max_right _ _
  have hVu (y : ℝ) : C+U y ≤ V y := hV y ▸ le_max_left _ _
  have hL (σ : Ω → WithTop ℝ≥0) (hσ : AdmissibleStop F σ) : V x ≤ J τs σ := by
    let ρ := fun w => min (τs w) (σ w)
    have hρ : AdmissibleStop F ρ := (show IsStoppingTime F τs from hτs).min hσ
    have hB : C+U x ≤ J τs σ := by
      rw [← hBefore ρ hρ (fun _ => min_le_left _ _),← hI ρ hρ]
      apply integral_mono_ae ((integrable_const C).add (hInt ρ hρ)) (hGame τs σ hτs hσ)
      filter_upwards [hContact] with w hw
      change C + stoppedGain X U 0 x (fun _ => 0) ρ w ≤
        gameGain X (putGain K) (fun y => putGain K y + δ) 0 x (fun _ => δ) (fun _ => δ) τs σ w
      rcases le_or_gt (τs w) (σ w) with h|h
      · rw [gameGain,if_pos h]
        cases ht : τs w using WithTop.recTopCoe with
        | top =>
          have hs : σ w = ⊤ := top_unique (ht ▸ h)
          simpa [stoppedGain,ρ,ht,hs] using hC
        | coe t => simpa [stoppedGain,ρ,min_eq_left h,ht,hw t ht] using hVu (x+X t w)
      · rw [gameGain,if_neg (not_le_of_gt h)]
        cases ht : σ w using WithTop.recTopCoe with
        | top => exact (ne_top_of_lt h ht).elim
        | coe t => simpa [stoppedGain,ρ,min_eq_right h.le,ht] using
            (hVu (x+X t w)).trans (hUp (x+X t w))
    have hD : δ ≤ J τs σ := by
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono_ae (integrable_const (μ := P) δ) (hGame τs σ hτs hσ)
          (hContact.mono fun w hw => by
            rw [gameGain]
            split
            · cases ht : τs w using WithTop.recTopCoe with
              | top => simp [stoppedGain,ht]
              | coe t => simpa [stoppedGain,ht,hw t ht] using hVδ (x+X t w)
            · rename_i h
              cases ht : σ w using WithTop.recTopCoe with
              | top => exact (h (ht ▸ le_top)).elim
              | coe t =>
                simpa only [stoppedGain,ht,neg_zero,zero_mul,Real.exp_zero,one_mul] using
                  (show δ ≤ putGain K (x+X t w) + δ from
                    le_add_of_nonneg_left (le_max_right _ _)))
    rw [hV]
    exact max_le hB hD
  have hU (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) : J τ σs ≤ V x := by
    rcases hRun with ⟨hFinite,hStay⟩|⟨hNow,hV0⟩
    · let ρ := fun w => min (τ w) (σs w)
      have hρ : AdmissibleStop F ρ := (show IsStoppingTime F τ from hτ).min hσs
      apply le_trans _ (hVu x)
      -- Use the cap and then the one-player super-expectation.
      have h0 : J τ σs ≤ ∫ w, C + stoppedGain X U 0 x (fun _ => 0) ρ w ∂P := by
        apply integral_mono_ae (hGame τ σs hτ hσs) ((integrable_const C).add (hInt ρ hρ))
        filter_upwards [hFinite,hStay,hCancel] with w hF hS hCa
        change gameGain X (putGain K) (fun y => putGain K y + δ) 0 x
          (fun _ => δ) (fun _ => δ) τ σs w ≤ C + stoppedGain X U 0 x (fun _ => 0) ρ w
        rcases le_or_gt (τ w) (σs w) with h|h
        · rw [gameGain,if_pos h]
          cases ht : τ w using WithTop.recTopCoe with
          | top => exact (hF (top_unique (ht ▸ h))).elim
          | coe t => simpa [stoppedGain,ρ,min_eq_left h,ht] using
              ((hLow (x+X t w)).trans_eq (hS t (ht ▸ h)))
        · rw [gameGain,if_neg (not_le_of_gt h)]
          cases ht : σs w using WithTop.recTopCoe with
          | top => exact (hF ht).elim
          | coe t => simpa [stoppedGain,ρ,min_eq_right h.le,ht] using
              ((hCa t ht).symm.trans (hS t (ht.symm ▸ le_rfl))).le
      rw [hI ρ hρ] at h0
      exact h0.trans (add_le_add_right (hUpper ρ hρ) C)
    · rw [hV0]
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono_ae (hGame τ σs hτ hσs) (integrable_const (μ := P) (putGain K x+δ))
          (hNow.mono fun w hw => by
            rw [gameGain]
            split
            · rename_i h
              have ht : τ w = (0 : WithTop ℝ≥0) := le_antisymm (hw ▸ h) bot_le
              simpa [stoppedGain,ht,hX0] using (show putGain K x ≤ putGain K x + δ from le_add_of_nonneg_right hδ)
            · simpa [stoppedGain,hw,hX0])
  exact gameValueFromBoundsV1 P F X (putGain K) (fun y => putGain K y+δ) 0 x (V x)
    (fun _ => δ) (fun _ => δ) τs σs hτs hσs (hδ.trans (hVδ x)) hU hL
