-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.minimizerDistance_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:55.107602+00:00
-- url     : https://prove2.me/submissions/c4524771-58cd-4600-b5b8-c9dd5c0aea2c

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_8a.hex_76.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_global_minimizer_norm_ge_half
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_5f.hex_2b.Thm_V7_aboveLowerOutsideGradient
import Theorems.hex_d6.hex_15.Thm_V7_aboveLowerQueryGap


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerObjectiveData p d T)
    (hp : 2 < p) (hassum : LowerObjectiveAssumptions data) :
    (1 / 4 : ℝ) < minimizerDistance p data.completedOracle data.x0 ∧
      minimizerDistance p data.completedOracle data.x0 < 4 := by
  have hgapPack := V7.aboveLowerQueryGap p hp d T data hassum
  have houtPack := V7.aboveLowerOutsideGradient p hp d T data hassum
  obtain ⟨minimizer, hmin, hgap⟩ := hgapPack.2
  have hhalf := global_minimizer_norm_ge_half data hp hassum hmin
  have hfour := houtPack.2 minimizer hmin
  have hx0 : data.x0 = 0 := hassum.1.2.2.2.2.1
  let distances : Set ℝ :=
    (fun x : Point d => lpNorm p (x - data.x0)) ''
      O3.MinimizerSet data.completedOracle.value
  have hnonempty : distances.Nonempty := ⟨lpNorm p (minimizer - data.x0),
    ⟨minimizer, hmin, rfl⟩⟩
  have hbelow : BddBelow distances := ⟨0, by
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    exact O3.lpNorm_nonneg p (x - data.x0)⟩
  constructor
  · have hlower : (1 / 2 : ℝ) ≤ sInf distances := by
      apply le_csInf hnonempty
      intro r hr
      rcases hr with ⟨x, hx, rfl⟩
      rw [hx0]
      have hsub : x - (0 : Point d) = x := by module
      change (1 / 2 : ℝ) ≤ lpNorm p (x - (0 : Point d))
      rw [hsub]
      exact global_minimizer_norm_ge_half data hp hassum hx
    change (1 / 4 : ℝ) < sInf distances
    linarith
  · have hupper : sInf distances ≤ lpNorm p (minimizer - data.x0) :=
      csInf_le hbelow ⟨minimizer, hmin, rfl⟩
    change sInf distances < 4
    rw [hx0] at hupper
    have hsub : minimizer - (0 : Point d) = minimizer := by module
    rw [hsub] at hupper
    linarith
end V7.Stage5AboveTwoLowerS5A2Envelope
