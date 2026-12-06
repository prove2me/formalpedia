-- Prove2me | solution 1 for Kyprianou.Ch09.Games.correctedGameSaddleVerificationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:25:15.31192+00:00
-- url     : https://prove2.me/submissions/03441858-9798-4876-8099-f086a4d74d04

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification
import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Theorems.hex_60.hex_f8.Thm_Kyprianou_Ch09_Games_gameValueFromBoundsV1
import Theorems.hex_28.hex_08.Thm_Kyprianou_Ch09_Games_discountedCandidateBeforeStopV1
import Theorems.hex_f4.hex_da.Thm_Kyprianou_Ch09_Games_gameCutoffComparisonV1
import Theorems.hex_a9.hex_34.Thm_Kyprianou_Ch09_Games_gameCutoffExpectationV1
import Theorems.hex_58.hex_14.Thm_Kyprianou_Ch09_Games_boundedDominatedSubmartingaleStoppingV1
import Theorems.hex_d3.hex_96.Thm_Kyprianou_Ch09_boundedAEStoppedEvaluationV1
import Theorems.hex_df.hex_bc.Thm_Kyprianou_Ch09_boundedRightContinuousSupermartingaleStoppingV1

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal

private theorem cap_coe (τ σ : WithTop ℝ≥0) (n : ℝ≥0) :
    (gameCap τ σ n : WithTop ℝ≥0) = min (min τ σ) (↑(n : ℝ≥0) : WithTop ℝ≥0) := by
  unfold gameCap
  cases h : min τ σ with
  | top => exact (min_eq_right le_top).symm
  | coe t => exact WithTop.coe_min _ _

private theorem gain_eq {Ω : Type}
    (X : ℝ≥0 → Ω → ℝ) (G H : ℝ → ℝ) (q x : ℝ)
    (termG termH : Ω → ℝ) (τ σ : Ω → WithTop ℝ≥0) (w : Ω) :
    gameGain X G H q x termG termH τ σ w =
      pathGamePayoff (fun t : ℝ≥0 => Real.exp (-q * (t:ℝ)) * G (x + X t w))
        (fun t : ℝ≥0 => Real.exp (-q * (t:ℝ)) * H (x + X t w))
        (termG w) (τ w) (σ w) := by
  unfold gameGain pathGamePayoff
  rcases le_or_gt (τ w) (σ w) with h|h
  · rw [if_pos h]
    cases ht : τ w using WithTop.recTopCoe with
    | top =>
      have hs : σ w = ⊤ := top_unique (ht ▸ h)
      simp [ht, hs, stoppedGain]
    | coe t =>
      have hc : (t : WithTop ℝ≥0) ≤ σ w := ht ▸ h
      rw [if_neg (fun hh => WithTop.coe_ne_top hh.1), if_pos hc]
      simp only [stoppedGain, ht, WithTop.untopD_coe]
  · have hne : σ w ≠ ⊤ := ne_top_of_lt h
    rw [if_neg (not_le_of_gt h), if_neg (fun hh => hne hh.2), if_neg (not_le_of_gt h)]
    cases hs : σ w using WithTop.recTopCoe with
    | top => exact (hne hs).elim
    | coe t => simp only [stoppedGain, hs, WithTop.untopD_coe]

/-- Corrected Lemma 9.13. An integrable envelope dominates actual gains at
all finite times. At double infinity, the two candidate limits used by
the verification agree with the prescribed terminal gain. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (G H V : ℝ → ℝ)
    (τs σs : ℝ → Ω → WithTop ℝ≥0) (termG termH : ℝ → Ω → ℝ)
    (hX : SourceModel P X F) (hq : 0 ≤ q) (hGH : GamePayoffDomain G H)
    (hEnvelope : ∀ x : ℝ, ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, Real.exp (-q*(t:ℝ)) * H (x + X t w) ≤ M w)
    (hTermG : ∀ x, ∀ᵐ w ∂P, σs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * G (x + X t w)) atTop (𝓝 (termG x w)))
    (hTermV : ∀ x, ∀ᵐ w ∂P, τs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * V (x + X t w)) atTop (𝓝 (termG x w)))
    (hτs : ∀ x, AdmissibleStop F (τs x)) (hσs : ∀ x, AdmissibleStop F (σs x))
    (hLo : ∀ x : ℝ, G x ≤ V x) (hHi : ∀ x : ℝ, V x ≤ H x)
    (hMG : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs x w = ↑t → V (x + X t w) = G (x + X t w))
    (hMH : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs x w = ↑t → V (x + X t w) = H (x + X t w))
    (hSub : ∀ x, Submartingale (stoppedDiscountedValue X V q x (τs x)) F P)
    (hSuper : ∀ x, Supermartingale (stoppedDiscountedValue X V q x (σs x)) F P)
    (hRτ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (τs x) s w) (Ici t) t)
    (hRσ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (σs x) s w) (Ici t) t) :
    ∀ x : ℝ,
      genericGameValue P F X G H q x (termG x) (termH x) = V x ∧
      (∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
        (∫ w, gameGain X G H q x (termG x) (termH x) τ (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ∧
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) σ w ∂P)) := by
  intro x
  obtain ⟨M,hM,hEn⟩ := hEnvelope x
  let L := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) * G (x + X t w)
  let U := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) * H (x + X t w)
  let C := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) * V (x + X t w)
  have hL (t : ℝ≥0) w : L t w ≤ C t w :=
    mul_le_mul_of_nonneg_left (hLo _) (Real.exp_nonneg _)
  have hU (t : ℝ≥0) w : C t w ≤ U t w :=
    mul_le_mul_of_nonneg_left (hHi _) (Real.exp_nonneg _)
  have hL0 (t : ℝ≥0) w : 0 ≤ L t w :=
    mul_nonneg (Real.exp_nonneg _) (hGH.2.2 _).1
  have hC0 (t : ℝ≥0) w : 0 ≤ C t w := (hL0 t w).trans (hL t w)
  have hU0 (t : ℝ≥0) w : 0 ≤ U t w := (hC0 t w).trans (hU t w)
  have hdom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ‖L t w‖ ≤ M w ∧ ‖U t w‖ ≤ M w ∧ ‖C t w‖ ≤ M w := by
    filter_upwards [hEn] with w hw
    intro t
    rw [Real.norm_of_nonneg (hL0 t w), Real.norm_of_nonneg (hU0 t w), Real.norm_of_nonneg (hC0 t w)]
    exact ⟨((hL t w).trans (hU t w)).trans (hw t), hw t, (hU t w).trans (hw t)⟩
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := by
    suffices hmX : Measurable[F t] (X t) from (hmX.mono (F.le t) le_rfl).aemeasurable
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    have hNat : MeasurableSpace.comap (X t) inferInstance ≤ PerfCorrMSQ.natFiltr X t := by
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup₂_of_le t le_rfl le_rfl
    exact hNat.trans le_sup_left
  have hXr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.1.cadlag_ae.mono fun _ h t => (h t).1
  have hEval (J : ℝ → ℝ) (hJ : Measurable J)
      (T : Ω → ℝ≥0) (n : ℝ≥0) (hT : IsStoppingTime F (fun w => ↑(T w)))
      (hn : ∀ w, T w ≤ n) :
      AEMeasurable (fun w => Real.exp (-q*(T w:ℝ)) * J (x + X (T w) w)) P := by
    have hx' := Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F X hXm hXr T hT n hn
    have ht' := Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F (fun (s : ℝ≥0) (_ : Ω) => (s:ℝ))
      (fun _ => aemeasurable_const) (ae_of_all _ fun _ _ => NNReal.continuous_coe.continuousWithinAt)
      T hT n hn
    exact (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul ht')).mul
      (hJ.comp_aemeasurable (aemeasurable_const.add hx'))
  have hCap (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) (n : ℕ) :
      let T := fun w => gameCap (τ w) (σ w) n
      IsStoppingTime F (fun w => (T w : WithTop ℝ≥0)) ∧
      (∀ w, T w ≤ n) ∧
      (∀ w, (T w : WithTop ℝ≥0) ≤ τ w) ∧
      (∀ w, (T w : WithTop ℝ≥0) ≤ σ w) := by
    intro T
    have he (w) : (T w : WithTop ℝ≥0) = min (min (τ w) (σ w)) (↑(n : ℝ≥0) : WithTop ℝ≥0) :=
      cap_coe _ _ _
    refine ⟨?_, fun w => WithTop.coe_le_coe.mp ?_, fun w => ?_, fun w => ?_⟩
    · simp_rw [he]; exact (hτ.min hσ).min_const (n : ℝ≥0)
    · rw [he]; exact min_le_right _ _
    · rw [he]; exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [he]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hStart (ρ : Ω → WithTop ℝ≥0) : (∫ w, stoppedDiscountedValue X V q x ρ 0 w ∂P) = V x := by
    have hw (w : Ω) : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ w := bot_le
    simp_rw [discountedCandidateBeforeStopV1 X V q x ρ 0 _ (hw _)]
    simp [hX.1.start_zero, measureReal_def]
  exact gameValueFromBoundsV1 P F X G H q x (V x) (termG x) (termH x)
    (τs x) (σs x) (hτs x) (hσs x) ((hGH.2.2 _).1.trans (hLo _))
    (fun τ hτ => by
      have hMeas (n : ℕ) :=
        hCap τ (σs x) hτ (hσs x) n
      obtain ⟨hInt, _, hLim⟩ := gameCutoffExpectationV1 P F L U L τ (σs x) hτ (hσs x)
        (termG x) M hM (hdom.mono fun w hw t => ⟨(hw t).1,(hw t).2.1,(hw t).1⟩)
        (fun n => ⟨hEval G hGH.1.measurable _ n (hMeas n).1 (hMeas n).2.1,
          hEval H hGH.2.1.measurable _ n (hMeas n).1 (hMeas n).2.1,
          hEval G hGH.1.measurable _ n (hMeas n).1 (hMeas n).2.1⟩)
        ((hTermG x).mono fun _ h _ => h)
      change Tendsto _ atTop (𝓝 (∫ w,
        pathGamePayoff (fun t => L t w) (fun t => U t w) (termG x w) (τ w) (σs x w) ∂P)) at hLim
      rw [integral_congr_ae (ae_of_all _ fun w => (gain_eq X G H q x
        (termG x) (termH x) τ (σs x) w).symm)] at hLim
      refine le_of_tendsto_of_tendsto' hLim tendsto_const_nhds fun n => ?_
      let T := fun w => gameCap (τ w) (σs x w) n
      let Z := stoppedDiscountedValue X V q x (σs x)
      have hZ0 (t : ℝ≥0) (w : Ω) : 0 ≤ Z t w := by
        unfold Z stoppedDiscountedValue
        split
        · cases h : σs x w using WithTop.recTopCoe with
          | top => simpa [h, C] using hC0 t w
          | coe s => simpa [h, C] using hC0 s w
        · exact hC0 _ _
      obtain ⟨hi,hs⟩ := Kyprianou.Ch09.boundedRightContinuousSupermartingaleStoppingV1 P F Z
        (hSuper x) hZ0 (hRσ x) T (hMeas n).1 n (hMeas n).2.1
      have hle := integral_mono_ae (hInt n) hi <| (hMH x).mono fun w hw => by
        change _ ≤ stoppedDiscountedValue X V q x (σs x) (T w) w
        rw [discountedCandidateBeforeStopV1 X V q x (σs x) (T w) w ((hMeas n).2.2.2 w)]
        exact (gameCutoffComparisonV1 (fun t => L t w) (fun t => U t w) (fun t => C t w)
          (τ w) (σs x w) n).2.1 (fun t => hL t w)
          (fun s h => by simp only [C, U, hw s h])
      exact hle.trans (hs.trans_eq (hStart (σs x))))
    (fun σ hσ => by
      have hMeas (n : ℕ) := hCap (τs x) σ (hτs x) hσ n
      let Z := stoppedDiscountedValue X V q x (τs x)
      have hEq (n : ℕ) (w : Ω) :
          Z (gameCap (τs x w) (σ w) n) w = C (gameCap (τs x w) (σ w) n) w :=
        discountedCandidateBeforeStopV1 X V q x (τs x) _ w ((hMeas n).2.2.1 w)
      obtain ⟨hInt, _, hLim⟩ := gameCutoffExpectationV1 P F L U C (τs x) σ (hτs x) hσ
        (termG x) M hM hdom
        (fun n => ⟨hEval G hGH.1.measurable _ n (hMeas n).1 (hMeas n).2.1,
          hEval H hGH.2.1.measurable _ n (hMeas n).1 (hMeas n).2.1,
          (Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F Z
            (fun t => ((hSub x).1 t).measurable.mono (F.le t) le_rfl |>.aemeasurable)
            (hRτ x) _ (hMeas n).1 n (hMeas n).2.1).congr (ae_of_all _ (hEq n))⟩)
        ((hTermV x).mono fun _ h ht _ => h ht)
      change Tendsto _ atTop (𝓝 (∫ w,
        pathGamePayoff (fun t => L t w) (fun t => U t w) (termG x w) (τs x w) (σ w) ∂P)) at hLim
      rw [integral_congr_ae (ae_of_all _ fun w => (gain_eq X G H q x
        (termG x) (termH x) (τs x) σ w).symm)] at hLim
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hLim fun n => ?_
      let T := fun w => gameCap (τs x w) (σ w) n
      have hZD : ∀ᵐ w ∂P, ∀ t, ‖Z t w‖ ≤ M w := by
        filter_upwards [hdom] with w hw
        intro t
        unfold Z stoppedDiscountedValue
        split
        · cases h : τs x w using WithTop.recTopCoe with
          | top => simpa [h, C] using (hw t).2.2
          | coe s => simpa [h, C] using (hw s).2.2
        · exact (hw _).2.2
      have hs := boundedDominatedSubmartingaleStoppingV1 P F Z (hSub x) (hRτ x)
        M hM hZD T (hMeas n).1 n (hMeas n).2.1
      have hzM := Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F Z
        (fun t => ((hSub x).1 t).measurable.mono (F.le t) le_rfl |>.aemeasurable)
        (hRτ x) T (hMeas n).1 n (hMeas n).2.1
      have hzI : Integrable (fun w => Z (T w) w) P :=
        hM.mono' hzM.aestronglyMeasurable (hZD.mono fun w hw => hw (T w))
      have hle := integral_mono_ae hzI (hInt n) <| (hMG x).mono fun w hw => by
        change Z (gameCap (τs x w) (σ w) n) w ≤ _
        rw [hEq n w]
        exact (gameCutoffComparisonV1 (fun t => L t w) (fun t => U t w) (fun t => C t w)
          (τs x w) (σ w) n).2.2 (fun t => hU t w)
          (fun s h => by simp only [C, L, hw s h])
      rw [hStart (τs x)] at hs
      exact hs.trans hle)
