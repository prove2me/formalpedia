-- Prove2me | solution 1 for Mata2024.zero_barrier_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:25:42.963695+00:00
-- url     : https://prove2.me/submissions/88962305-adf1-482b-8fe0-6ac6d4f01f32

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_bf.Thm_Mata2024_Bridges_zeroCashWidthContinuousFromUnitMoment
import Theorems.hex_8a.hex_09.Thm_Mata2024_Bridges_occupationWidthLipschitz
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hbv : BV M) (x : ℝ) :
  Tendsto (fun b => barrierValue M q r β b x w) (𝓝[>] 0)
      (𝓝 (barrierValue M q r β 0 x w)) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let α := q+r
  let L := β*α/r
  have ha : 0 < α := add_pos hq hr
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (zero_lt_one.trans hβ).le ha.le) hr.le
  have hL (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (huv : u ≤ v) : |w v-w u| ≤ L*(v-u) := by
    obtain ⟨h0,h1⟩ := hw.2.2.2.1 u hu v huv
    rwa [abs_of_nonneg h0]
  have h := Mata2024.Bridges.zeroCashWidthContinuousFromUnitMoment P F N hM.1 α ha x hbv
  have eL : Tendsto (VL M α x) (𝓝[>] (0:ℝ)) (𝓝 (VL M α x 0)) := h.1
  have eR : Tendsto (VR M α x) (𝓝[>] (0:ℝ)) (𝓝 (VR M α x 0)) := h.2
  let A (b : ℝ) := fullOccupation M α x (barrier M b x) w
  have hZ : Tendsto (fun b : ℝ => b) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hB : Tendsto (fun b : ℝ => L*b/α) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hZ).div_const α
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (A 0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with b hb
    simpa only [Real.dist_eq,A,sub_zero] using Mata2024.Bridges.occupationWidthLipschitz P F M
      α x 0 b L ha (Or.inr ⟨rfl,hbv⟩) hb w hw.1 hL hL0
  exact (eL.sub (tendsto_const_nhds.mul eR)).add (tendsto_const_nhds.mul hA)
