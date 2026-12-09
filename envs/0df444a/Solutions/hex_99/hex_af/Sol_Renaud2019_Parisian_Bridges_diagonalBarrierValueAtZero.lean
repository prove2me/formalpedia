-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.diagonalBarrierValueAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:36:27.051298+00:00
-- url     : https://prove2.me/submissions/10f725b9-0741-47c2-927d-706f7c9bbc2f

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_6e.Thm_Renaud2019_Parisian_Bridges_barrierCashRightLimitAtZero
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 ≤ p) (hPol : ∀ b ≥ 0, IsParisianPolicy L b (barrierStrategy L b b))
    (Z g : ℝ → ℝ) (hZ : Continuous Z) (hg : ContinuousWithinAt g (Ici 0) 0) (hg0 : g 0 ≠ 0)
    (hPos : ∀ b > 0, occupationPolicyValue L p q b (barrierStrategy L b b) =
      ENNReal.ofReal (Z b/g b)) :
    occupationPolicyValue L p q 0 (barrierStrategy L 0 0) = ENNReal.ofReal (Z 0/g 0) := by
  let b (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hm : Antitone b := by
    intro n m hnm
    have hn : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := Bridges.barrierCashRightLimitAtZero L p q hp b hm (fun n => (hb n).le) ht hPol
    (by rw [hPos _ (hb 0)]; exact ENNReal.ofReal_ne_top)
  simp_rw [hPos _ (hb _)] at H
  have hB : Tendsto b atTop (𝓝[Ici (0:ℝ)] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b ht (Eventually.of_forall fun n => (hb n).le)
  have hR : Tendsto (fun n => Z (b n)/g (b n)) atTop (𝓝 (Z 0/g 0)) :=
    (hZ.continuousAt.tendsto.comp ht).div (hg.tendsto.comp hB) hg0
  exact tendsto_nhds_unique H (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR)
