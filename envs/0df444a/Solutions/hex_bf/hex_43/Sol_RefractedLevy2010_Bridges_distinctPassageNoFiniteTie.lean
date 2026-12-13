-- Prove2me | solution 1 for RefractedLevy2010.Bridges.distinctPassageNoFiniteTie
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.439438+00:00
-- url     : https://prove2.me/submissions/0010b487-c01b-4d3f-9352-8b30055ed1f0

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b : ℝ) (hb : b ≤ U 0 ω) (ha : U 0 ω ≤ a) (hba : b < a) :
    lower U b ω = upper U a ω → upper U a ω = ⊤ := by
  intro he
  by_contra hf
  let t := (upper U a ω).toNNReal
  have hUt : upper U a ω = (t : ℝ≥0∞) := (ENNReal.coe_toNNReal hf).symm
  let F : ℝ≥0 → Ω → ℝ := fun s ω => U s ω - b
  let G : ℝ≥0 → Ω → ℝ := fun s ω => a - U s ω
  have hF : lower F 0 ω = lower U b ω := by simp [lower,F,sub_neg]
  have hG : lower G 0 ω = upper U a ω := by simp [lower,upper,G,sub_neg]
  have h1 := (Bridges.finiteRuinAtBoundary F ω
    (fun t => (hR t).sub continuousWithinAt_const) (sub_nonneg.mpr hb) t
      (hF.trans (he.trans hUt))).1
  have h2 := (Bridges.finiteRuinAtBoundary G ω
    (fun t => continuousWithinAt_const.sub (hR t)) (sub_nonneg.mpr ha) t
      (hG.trans hUt)).1
  dsimp [F] at h1
  dsimp [G] at h2
  linarith
