-- Prove2me | solution 1 for KLP2012.lemma6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:22:59.894503+00:00
-- url     : https://prove2.me/submissions/d53611a4-f772-4886-af68-fef6cf1345bb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ee.hex_bd.Thm_KLP2012_Bridges_refractionCandidateGenerator
import Theorems.hex_64.hex_be.Thm_KLP2012_Bridges_hjbFromIdentities
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    generatorIdentities X q δ b (refractionValue Wtilde W q δ φ b) ∧
      (generatorHJB X q δ (refractionValue Wtilde W q δ φ b) ↔
        derivativeCondition b (refractionValue Wtilde W q δ φ b)) := by

  have hI := KLP2012.Bridges.refractionCandidateGenerator X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha b hb
  exact ⟨hI,KLP2012.Bridges.hjbFromIdentities X q δ b hδ.1 hb.1.1 _ hI⟩

