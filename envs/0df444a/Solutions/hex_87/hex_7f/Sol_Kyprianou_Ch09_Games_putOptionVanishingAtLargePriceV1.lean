-- Prove2me | solution 1 for Kyprianou.Ch09.Games.putOptionVanishingAtLargePriceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:46:03.558136+00:00
-- url     : https://prove2.me/submissions/57516d65-17d2-4b01-852e-457b1af343ed

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A fixed finite random lower bound on the path gives a uniform envelope
over all stopping strategies. Its expectation tends to zero at high prices. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK : 0 < K)
    (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hB : ∀ᵐ w ∂P, ∀ t : ℝ≥0, Y w ≤ X t w) :
    Tendsto (fun x : ℝ => optionValue P F X (putGain K) 0 x (fun _ => 0))
      atTop (𝓝 0) := by
  let E := fun x : ℝ => fun w : Ω => putGain K (x + Y w)
  have hp (x : ℝ) (w : Ω) : 0 ≤ E x w := le_max_right _ _
  have hk (x : ℝ) (w : Ω) : E x w ≤ K :=
    max_le (sub_le_self K (Real.exp_nonneg _)) hK.le
  have hm (x : ℝ) : AEStronglyMeasurable (E x) P := by
    have hPut : Measurable (putGain K) :=
      (measurable_const.sub Real.continuous_exp.measurable).max measurable_const
    exact (hPut.comp_aemeasurable (aemeasurable_const.add hY)).aestronglyMeasurable
  have hi (x : ℝ) : Integrable (E x) P :=
    (integrable_const (μ := P) K).mono' (hm x)
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hp x w)]; exact hk x w)
  have hT : Tendsto (fun x : ℝ => ∫ w, E x w ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Ω => K) (Eventually.of_forall hm)
      (Eventually.of_forall ?_) (integrable_const K) (ae_of_all _ ?_)
    · intro x
      exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hp x w)]; exact hk x w
    · intro w
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (Real.log K - Y w)] with x hx
      have hel : K ≤ Real.exp (x + Y w) := by
        rw [← Real.exp_log hK, Real.exp_le_exp]
        linarith
      exact (max_eq_right (sub_nonpos.mpr hel)).symm
  let never : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have hn : AdmissibleStop F never := by
    intro t
    simp [never]
  have hs (x : ℝ) : 0 ∈ {z : ℝ | ∃ τ : Ω → WithTop ℝ≥0,
      AdmissibleStop F τ ∧ z = ∫ w, stoppedGain X (putGain K) 0 x
        (fun _ => 0) τ w ∂P} := ⟨never, hn, by simp [stoppedGain, never]⟩
  have hu (x : ℝ) (τ : Ω → WithTop ℝ≥0) :
      (∫ w, stoppedGain X (putGain K) 0 x (fun _ => 0) τ w ∂P) ≤
        ∫ w, E x w ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ ?_) (hi x) ?_
    · intro w
      cases h : τ w using WithTop.recTopCoe with
      | top => simp [stoppedGain, h]
      | coe t => simp [stoppedGain, h, putGain]
    · filter_upwards [hB] with w hw
      cases h : τ w using WithTop.recTopCoe with
      | top => simpa [stoppedGain, h] using hp x w
      | coe t =>
        simp only [stoppedGain, h, neg_zero, zero_mul, Real.exp_zero, one_mul, E, putGain]
        exact max_le_max_right _ <| sub_le_sub_left
          (Real.exp_le_exp.mpr (add_le_add_right (hw t) x)) K
  have huv : ∀ x : ℝ,
      optionValue P F X (putGain K) 0 x (fun _ => 0) ≤ ∫ w, E x w ∂P := by
    intro x
    unfold optionValue
    exact csSup_le ⟨0, hs x⟩ (by rintro r ⟨τ, _, rfl⟩; exact hu x τ)
  have hlv : ∀ x : ℝ, 0 ≤ optionValue P F X (putGain K) 0 x (fun _ => 0) := by
    intro x
    unfold optionValue
    exact le_csSup ⟨_, by rintro r ⟨τ, _, rfl⟩; exact hu x τ⟩ (hs x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT hlv huv
