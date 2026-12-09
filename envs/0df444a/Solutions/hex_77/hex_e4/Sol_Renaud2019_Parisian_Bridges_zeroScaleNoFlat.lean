-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.zeroScaleNoFlat
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:31.30207+00:00
-- url     : https://prove2.me/submissions/c2635188-72ee-4dc9-8552-3983442c95ed

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_3b.hex_e7.Thm_Renaud2019_Parisian_Bridges_bvZeroScaleNoFlat
import Theorems.hex_15.hex_d1.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatForcesMarginalLowerBound
import Theorems.hex_ff.hex_72.Thm_Renaud2019_Parisian_Bridges_marginalLowerBoundGivesNonnegative
import Theorems.hex_28.hex_eb.Thm_Renaud2019_Parisian_Bridges_nonnegativeMarginalsMonotoneContinuous
import Theorems.hex_bb.hex_9b.Thm_Renaud2019_Parisian_Bridges_monotoneContinuousPsiIdentity
import Theorems.hex_24.hex_b3.Thm_Renaud2019_Parisian_Bridges_uvPsiStrictExponentialGap
import Theorems.hex_e5.hex_05.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_unbounded_variation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The exact zero-discount scale of a nonmonotone spectrally negative risk
process rises beyond every finite reserve. The BV proof is the renewal jump
gap; the unbounded-variation proof rules out an induced uniform lower bound
of the underlying marginals by their strictly positive Laplace exponent gap. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, 0 < L.ψ s) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by
  by_cases hBV : L.BoundedVariation
  · exact Renaud2019.Parisian.Bridges.bvZeroScaleNoFlat L hL W hW hBV hLarge
  intro x hx
  by_contra! hNo
  let b := x+1
  have hb : 0 < b := by dsimp [b]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have he (y : ℝ) (hy : x < y) : W x = W y :=
    le_antisymm (hW.2.2.2.1 hx (hx.trans hy.le) hy.le) (hNo y hy)
  have hf (a : ℝ) (ha : b ≤ a) : W b = W a := (he b hxb).symm.trans (he a (hxb.trans_le ha))
  have hBound := Renaud2019.Parisian.Bridges.uvScaleFlatForcesMarginalLowerBound L hBV W hW b hb hf
    (scaleFunction_strict_pos_of_unbounded_variation L 0 W hW hBV b hb)
  have hN := Renaud2019.Parisian.Bridges.marginalLowerBoundGivesNonnegative L b hBound
  have hMC := Renaud2019.Parisian.Bridges.nonnegativeMarginalsMonotoneContinuous L hN
  have hEq := Renaud2019.Parisian.Bridges.monotoneContinuousPsiIdentity L
    (hMC.mono fun _ h => h.1) (hMC.mono fun _ h => h.2)
  exact (Renaud2019.Parisian.Bridges.uvPsiStrictExponentialGap L hBV).ne hEq.symm
