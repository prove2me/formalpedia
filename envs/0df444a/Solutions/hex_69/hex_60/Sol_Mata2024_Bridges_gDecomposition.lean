-- Prove2me | solution 1 for Mata2024.Bridges.gDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:43:05.172654+00:00
-- url     : https://prove2.me/submissions/15287f8e-3d51-4461-a6d0-71df54a44470

import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_58.hex_8f.Thm_Mata2024_Bridges_upperPotentialAffine
import Theorems.hex_46.hex_34.Thm_Mata2024_Bridges_upperPayoffNonnegativeCongr
import Theorems.hex_e2.hex_c0.Thm_Mata2024_Bridges_constantUpperOccupation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (θ r β b : ℝ) (hθ : 0 < θ) (hr : 0 < r)
    (hb : 0 ≤ b) (w : ℝ → ℝ) (hw : Payoff w θ r β) :
    g M θ r β w b = β*nu M θ b + r*Hres M θ b (rightSlope w) b := by
  let L := β*θ/r
  obtain ⟨_,hs,hc,_,_,_,_⟩ := Mata2024.Bridges.concaveRightSlopes w L hw.2.2.1 hw.2.2.2.1
  let f (z : ℝ) := rightSlope w (max 0 z)
  have hMon : Antitone f := by
    intro x y hxy
    have H := max_le_max_left 0 hxy
    rcases H.eq_or_lt with he | h
    · exact (congrArg (rightSlope w) he).ge
    · exact (hc _ (le_max_left 0 x) _ h).1.trans (hc _ (le_max_left 0 x) _ h).2
  have hB (x : ℝ) : |f x| ≤ L := by
    rw [abs_of_nonneg (hs _ (le_max_left 0 x)).1]
    exact (hs _ (le_max_left 0 x)).2
  have hA := Mata2024.Bridges.upperPotentialAffine M θ b (β*θ) r L hθ hb f hMon.measurable hB
  have hCongr : Hres M θ b (fun y => β*θ-r*rightSlope w y) b =
      Hres M θ b (fun y => β*θ-r*f y) b := by
    apply Mata2024.Bridges.upperPayoffNonnegativeCongr M θ b b
    intro y hy
    dsimp [f]
    rw [max_eq_right hy]
  have hS : Hres M θ b f b = Hres M θ b (rightSlope w) b := by
    apply Mata2024.Bridges.upperPayoffNonnegativeCongr M θ b b
    intro y hy
    dsimp [f]
    rw [max_eq_right hy]
  have hT (ω : Ω) : strictBelow (upper M b b) 0 ω = firstBelow (upper M b b) 0 ω := by
    have hZ : upper M b b 0 ω = b := by
      simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
    unfold strictBelow firstBelow
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht0 : 0 < t := by
        by_contra h
        have h0 : t = 0 := le_antisymm (le_of_not_gt h) bot_le
        rw [h0,hZ] at ht
        exact ht.not_ge hb
      exact ⟨t,ht0,ht,rfl⟩
    · rintro ⟨t,_,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
  have hConst := Mata2024.Bridges.constantUpperOccupation P F M θ b b hθ
  simp_rw [hT] at hConst
  change Hres M θ b (fun _ => 1) b = (1-nu M θ b)/θ at hConst
  unfold g
  rw [hCongr,hA,hS,hConst]
  field_simp [hθ.ne']
  ring
