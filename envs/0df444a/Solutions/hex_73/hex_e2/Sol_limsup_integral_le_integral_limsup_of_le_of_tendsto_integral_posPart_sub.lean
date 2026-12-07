-- Prove2me | solution 1 for limsup_integral_le_integral_limsup_of_le_of_tendsto_integral_posPart_sub
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:07.795909+00:00
-- url     : https://prove2.me/submissions/88b4b443-635d-47b0-b8f0-2d08b4e0f98c

import Batteries.Tactic.OpenPrivate
import Definitions.hex_e2.hex_bd.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F019
open private aemeasurable_limsup limsup_integral_le_integral_limsup_of_le_of_le' from Definitions.hex_e2.hex_bd.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F019

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.
section MartingalePartLimDef

section

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}

end

end MartingalePartLimDef

-- We define the predictable part in the Doob-Meyer decomposition: the process minus the càdlàg
-- martingale part.
section PredictablePartLimDef

end PredictablePartLimDef

-- We discretize a stopping time from the right along the meshes.
section MeshCeil

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

end MeshCeil

-- The mesh discretizations make the time index approximable, which gives optional sampling.
section MeshApprox

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

end MeshApprox

-- Convergence of the convex combinations of the predictable parts on the dense set.
section PredictablePartLimConv

end PredictablePartLimConv

-- Helper lemmas about limits of monotone functions.
section MonotoneLim

end MonotoneLim

section PredictablePartLimMono

end PredictablePartLimMono

section PredictableConvexStepPredictable

end PredictableConvexStepPredictable


theorem solution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} [Countable ι] {L : Filter ι} [L.NeBot]
    [L.IsCountablyGenerated] {X : ι → Ω → ℝ} {W Y : Ω → ℝ}
    (hX_int : ∀ i, Integrable (X i) P) (hW : Integrable W P) (hWX : ∀ i, W ≤ᵐ[P] X i)
    (hY : Integrable Y P)
    (hX_bdd : ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) L fun i ↦ X i ω)
    (h_tendsto : Tendsto (fun i ↦ ∫ ω, max (X i ω - Y ω) 0 ∂P) L (𝓝 0))
    (hL_int : Integrable (fun ω ↦ limsup (fun i ↦ X i ω) L) P) :
    limsup (fun i ↦ ∫ ω, X i ω ∂P) L ≤ ∫ ω, limsup (fun i ↦ X i ω) L ∂P := by
  have hmin_int : ∀ i, Integrable (fun ω ↦ X i ω ⊓ Y ω) P := fun i ↦ (hX_int i).inf hY
  have hpos_int : ∀ i, Integrable (fun ω ↦ max (X i ω - Y ω) 0) P :=
    fun i ↦ ((hX_int i).sub hY).pos_part
  have hWY_int : Integrable (fun ω ↦ W ω ⊓ Y ω) P := hW.inf hY
  have hmin_lb : ∀ i, (fun ω ↦ W ω ⊓ Y ω) ≤ᵐ[P] fun ω ↦ X i ω ⊓ Y ω := fun i ↦
    (hWX i).mono fun ω h ↦ inf_le_inf_right _ h
  have hmin_ub : ∀ i, (fun ω ↦ X i ω ⊓ Y ω) ≤ᵐ[P] Y := fun i ↦ .of_forall fun ω ↦ inf_le_right
  set u : ι → ℝ := fun i ↦ ∫ ω, X i ω ⊓ Y ω ∂P with hu_def
  set v : ι → ℝ := fun i ↦ ∫ ω, max (X i ω - Y ω) 0 ∂P with hv_def
  have h_pt : ∀ i ω, X i ω = X i ω ⊓ Y ω + max (X i ω - Y ω) 0 := by
    intro i ω
    rcases le_total (X i ω) (Y ω) with h | h
    · rw [inf_of_le_left h, max_eq_right (by linarith), add_zero]
    · rw [inf_of_le_right h, max_eq_left (by linarith)]
      ring
  have hsum : (fun i ↦ ∫ ω, X i ω ∂P) = u + v := by
    funext i
    rw [hu_def, hv_def, Pi.add_apply, ← integral_add (hmin_int i) (hpos_int i)]
    exact integral_congr_ae (.of_forall (h_pt i))
  have h_bdd_u : IsBoundedUnder (· ≤ ·) L u :=
    isBoundedUnder_of ⟨∫ ω, Y ω ∂P, fun i ↦ integral_mono_ae (hmin_int i) hY (hmin_ub i)⟩
  have h_cobdd_u : IsBoundedUnder (· ≥ ·) L u :=
    isBoundedUnder_of ⟨∫ ω, W ω ⊓ Y ω ∂P, fun i ↦ integral_mono_ae hWY_int (hmin_int i) (hmin_lb i)⟩
  have h_le : limsup (fun i ↦ ∫ ω, X i ω ∂P) L ≤ limsup u L :=
    calc limsup (fun i ↦ ∫ ω, X i ω ∂P) L = limsup (u + v) L := by rw [hsum]
      _ ≤ limsup u L + limsup v L :=
        limsup_add_le h_cobdd_u h_bdd_u
          (isCoboundedUnder_le_of_le L fun i ↦ integral_nonneg_of_ae
            (.of_forall fun ω ↦ le_max_right _ _)) h_tendsto.isBoundedUnder_le
      _ = limsup u L := by rw [show limsup v L = 0 from h_tendsto.limsup_eq, add_zero]
  have hL_min_int : Integrable (fun ω ↦ limsup (fun i ↦ X i ω ⊓ Y ω) L) P := by
    refine integrable_of_le_of_le
      (aemeasurable_limsup fun i ↦ (hmin_int i).aemeasurable).aestronglyMeasurable ?_ ?_ hWY_int hY
    · filter_upwards [hX_bdd, ae_all_iff.2 hmin_lb] with ω hbdd hlb
      refine le_limsup_of_le (hbdd.mono_le (.of_forall fun i ↦ inf_le_left)) fun c hc ↦ ?_
      obtain ⟨i, hi⟩ := (hc.and (Eventually.of_forall hlb)).exists
      exact hi.2.trans hi.1
    · filter_upwards [ae_all_iff.2 hmin_lb] with ω hlb
      exact limsup_le_of_le (isCoboundedUnder_le_of_le L hlb)
        (Eventually.of_forall fun i ↦ inf_le_right)
  refine h_le.trans ((limsup_integral_le_integral_limsup_of_le_of_le'
    (fun i ↦ (hmin_int i).aemeasurable) hWY_int hY hmin_lb hmin_ub).trans ?_)
  refine integral_mono_ae hL_min_int hL_int ?_
  filter_upwards [hX_bdd, ae_all_iff.2 hmin_lb] with ω hbdd hlb
  exact limsup_le_limsup (.of_forall fun i ↦ inf_le_left)
    (isCoboundedUnder_le_of_le L hlb) hbdd
