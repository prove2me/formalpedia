-- Prove2me | solution 1 for Kyprianou.Ch09.Games.gameCutoffExpectationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:51:29.825717+00:00
-- url     : https://prove2.me/submissions/b2db95f9-270d-4f3d-a5d3-c9ea52973a6d

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Theorems.hex_e3.hex_9e.Thm_Kyprianou_Ch09_Games_gameCutoffPathTendstoV1
import Theorems.hex_f4.hex_da.Thm_Kyprianou_Ch09_Games_gameCutoffComparisonV1

open Set Filter Topology MeasureTheory
open Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

private theorem ae_ite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Set Ω) (hs : MeasurableSet s) (f g : Ω → ℝ)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) [DecidablePred (· ∈ s)] :
    AEMeasurable (fun w => if w ∈ s then f w else g w) P := by
  have h := (hf.indicator hs).add (hg.indicator hs.compl)
  convert h using 1
  funext w
  by_cases hW : w ∈ s <;> simp [Set.indicator, hW]

/-- Uniform time domination turns the pathwise cutoff limit into convergence
of the expected gains, with no extra measurability premise at infinity. -/
theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (L H U : ℝ≥0 → Ω → ℝ)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (terminal : Ω → ℝ) (M : Ω → ℝ) (hM : Integrable M P)
    (hdom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ‖L t w‖ ≤ M w ∧ ‖H t w‖ ≤ M w ∧ ‖U t w‖ ≤ M w)
    (hm : ∀ n : ℕ, let T := fun w => gameCap (τ w) (σ w) n
      AEMeasurable (fun w => L (T w) w) P ∧
      AEMeasurable (fun w => H (T w) w) P ∧ AEMeasurable (fun w => U (T w) w) P)
    (hterm : ∀ᵐ w ∂P, τ w = ⊤ → σ w = ⊤ →
      Tendsto (fun t : ℝ≥0 => U t w) atTop (𝓝 (terminal w))) :
    let B := fun n : ℕ => fun w : Ω =>
      cappedGamePayoff (fun t => L t w) (fun t => H t w) (fun t => U t w) (τ w) (σ w) n
    let G := fun w : Ω => pathGamePayoff (fun t => L t w) (fun t => H t w)
      (terminal w) (τ w) (σ w)
    (∀ n, Integrable (B n) P) ∧ Integrable G P ∧
      Tendsto (fun n => ∫ w, B n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by
  classical
  intro B G
  have hx (n : ℕ) (w : Ω) :
      B n w = let t := gameCap (τ w) (σ w) n
        if τ w ≤ σ w ∧ τ w ≤ ↑(n : ℝ≥0) then L t w
        else if σ w < τ w ∧ σ w ≤ ↑(n : ℝ≥0) then H t w
        else U t w :=
    (gameCutoffComparisonV1 (fun t => L t w) (fun t => H t w) (fun t => H t w)
      (τ w) (σ w) n).1 (fun t => U t w)
  have hMeas (n : ℕ) : AEMeasurable (B n) P := by
    let T := fun w => gameCap (τ w) (σ w) n
    let s := {w | τ w ≤ σ w ∧ τ w ≤ ↑(n : ℝ≥0)}
    let r := {w | σ w < τ w ∧ σ w ≤ ↑(n : ℝ≥0)}
    have hs : MeasurableSet s :=
      (measurableSet_le hτ.measurable' hσ.measurable').inter
        (measurableSet_le hτ.measurable' measurable_const)
    have hr : MeasurableSet r :=
      (measurableSet_lt hσ.measurable' hτ.measurable').inter
        (measurableSet_le hσ.measurable' measurable_const)
    have h := ae_ite P s hs (fun w => L (T w) w)
      (fun w => if w ∈ r then H (T w) w else U (T w) w) (hm n).1
      (ae_ite P r hr _ _ (hm n).2.1 (hm n).2.2)
    convert h using 1
    funext w
    exact hx n w
  have hN (n : ℕ) : ∀ᵐ w ∂P, ‖B n w‖ ≤ M w := by
    filter_upwards [hdom] with w hw
    rw [hx]
    dsimp only
    split
    · exact (hw _).1
    · split
      · exact (hw _).2.1
      · exact (hw _).2.2
  have hL : ∀ᵐ w ∂P, Tendsto (fun n => B n w) atTop (𝓝 (G w)) := by
    filter_upwards [hterm] with w hw
    apply gameCutoffPathTendstoV1
    intro ht hs
    exact (hw ht hs).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => hM.mono' (hMeas n).aestronglyMeasurable (hN n), ?_, ?_⟩
  · have hmG : AEMeasurable G P := aemeasurable_of_tendsto_metrizable_ae atTop hMeas hL
    refine hM.mono' hmG.aestronglyMeasurable ?_
    filter_upwards [hL, ae_all_iff.mpr hN] with w hl hn
    exact le_of_tendsto_of_tendsto' hl.norm tendsto_const_nhds hn
  · exact tendsto_integral_of_dominated_convergence M
      (fun n => (hMeas n).aestronglyMeasurable) hM hN hL
