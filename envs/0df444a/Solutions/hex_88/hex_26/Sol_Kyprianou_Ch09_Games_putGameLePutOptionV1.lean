-- Prove2me | solution 1 for Kyprianou.Ch09.Games.putGameLePutOptionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:44:14.844667+00:00
-- url     : https://prove2.me/submissions/b15c6868-5669-4e6b-8a81-321ec120b423

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- A minimizer who never cancels pays the ordinary perpetual put. Hence
no strictly positive constant low-penalty tail can be the value where that
ordinary put is smaller than the penalty. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    Kyprianou.Ch09.B1.penalisedPutGame P F X K δ x ≤
      Kyprianou.Ch09.B1.optionValue P F X (Kyprianou.Ch09.B1.putGain K) 0 x
        (fun _ => 0) := by
  let never : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have hn : AdmissibleStop F never := by
    intro t
    simp [never]
  have h0 (τ σ : Ω → WithTop ℝ≥0) :
      0 ≤ ∫ w, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => 0) (fun _ => δ) τ σ w ∂P := by
    apply integral_nonneg
    intro w
    unfold gameGain
    split
    · cases h : τ w using WithTop.recTopCoe with
      | top => simp [stoppedGain, h]
      | coe t => simp [stoppedGain, h, putGain]
    · cases h : σ w using WithTop.recTopCoe with
      | top => simpa [stoppedGain, h] using hδ
      | coe t => simpa [stoppedGain, h, putGain] using
          add_nonneg (le_max_right _ _) hδ
  let gain := fun τ : Ω → WithTop ℝ≥0 =>
    ∫ w, stoppedGain X (putGain K) 0 x (fun _ => 0) τ w ∂P
  have hGain (τ : Ω → WithTop ℝ≥0) : gain τ ≤ K := by
    have hlo (w : Ω) : 0 ≤ stoppedGain X (putGain K) 0 x (fun _ => 0) τ w := by
      cases h : τ w using WithTop.recTopCoe with
      | top => simp [stoppedGain, h]
      | coe t => simp [stoppedGain, h, putGain]
    have hhi (w : Ω) : stoppedGain X (putGain K) 0 x (fun _ => 0) τ w ≤ K := by
      cases h : τ w using WithTop.recTopCoe with
      | top => simpa [stoppedGain, h] using hK
      | coe t => simpa [stoppedGain, h, putGain, hK] using
          (sub_le_self K (Real.exp_nonneg (x + X t w)))
    have h := integral_mono_of_nonneg (ae_of_all P hlo) (integrable_const K)
      (ae_of_all P hhi)
    simpa [gain] using h
  have hGainCol (τ : Ω → WithTop ℝ≥0) : gain τ =
      ∫ w, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => 0) (fun _ => δ) τ never w ∂P := by
    simp [gain, gameGain, never]
  have hs (τ : Ω → WithTop ℝ≥0) :
      sInf {b : ℝ | ∃ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ ∧
        b = ∫ w, gameGain X (putGain K) (fun z => putGain K z + δ)
          0 x (fun _ => 0) (fun _ => δ) τ σ w ∂P} ≤ gain τ := by
    exact csInf_le ⟨0, by rintro b ⟨σ, _, rfl⟩; exact h0 τ σ⟩
      ⟨never, hn, hGainCol τ⟩
  unfold penalisedPutGame putGameValue optionValue
  refine csSup_le ⟨_, never, hn, rfl⟩ ?_
  rintro a ⟨τ, hτ, rfl⟩
  exact (hs τ).trans
    (le_csSup ⟨K, by rintro r ⟨τ', _, rfl⟩; exact hGain τ'⟩ ⟨τ, hτ, rfl⟩)
