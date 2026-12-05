-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSupImpulseCDFNonnegAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:05:22.465694+00:00
-- url     : https://prove2.me/submissions/15658292-c53f-4786-9fe2-c74d529d9a74

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_0f.hex_a4.Thm_Kyprianou_Ch08_StageB_scaleWeightedIntervalRightContinuousV1
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hW : Kyprianou.Ch08.StageB.HasSourceScaleFamily ψ W)
    (x a d y : ℝ) (hxa : x ≤ a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hd : 0 < d)
    (hStep : W 0 a < W 0 (a+d)) :
    let J := fun q z : ℝ => ∫ t in (0:ℝ)..z, W q t
    (∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      0 ≤ W q (a-x) * ((J q (y+d)-J q y)/(W q (a+d)-W q a)) -
        J q (max (y-x) 0)) →
    0 ≤ W 0 (a-x) * ((J 0 (y+d)-J 0 y)/(W 0 (a+d)-W 0 a)) -
      J 0 (max (y-x) 0) := by
  intro J hPos
  have hWright (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun q : ℝ => W q z) (𝓝[>] 0) (𝓝 (W 0 z)) := by
    obtain ⟨F,hF,hVal⟩ := Kyprianou.Ch08.StageB.source_result8_3_v2 ψ W hW z hz
    let G := fun q : ℝ => (F (q:ℂ)).re
    have hC : Continuous G :=
      Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)
    have hEq (q : ℝ) (hq : 0 ≤ q) : G q = W q z := by
      dsimp only [G]
      rw [hVal q hq,Complex.ofReal_re]
    have hT : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) :=
      (hC.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [hEq 0 le_rfl] at hT
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hEq q (show 0 < q from hq).le
  have hJright (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun q : ℝ => J q z) (𝓝[>] 0) (𝓝 (J 0 z)) := by
    rcases lt_or_eq_of_le hz with hp | he
    · have h := Kyprianou.Ch08.StageB.scaleWeightedIntervalRightContinuousV1
        ψ W hW z 0 0 hp le_rfl le_rfl
      simpa only [zero_mul,neg_zero,Real.exp_zero,one_mul] using h
    · subst z
      simp only [J,intervalIntegral.integral_same]
      exact tendsto_const_nhds
  let R (q : ℝ) := W q (a-x) * ((J q (y+d)-J q y)/(W q (a+d)-W q a)) -
    J q (max (y-x) 0)
  have hDen := (hWright (a+d) (add_nonneg ha hd.le)).sub (hWright a ha)
  have hNum := (hJright (y+d) (add_nonneg hy hd.le)).sub (hJright y hy)
  have hLim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) :=
    ((hWright (a-x) (sub_nonneg.mpr hxa)).mul (hNum.div hDen (sub_pos.mpr hStep).ne')).sub
      (hJright (max (y-x) 0) (le_max_right _ _))
  apply ge_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp hDen).1 0 (sub_pos.mpr hStep)]
    with q hq hqDen
  exact hPos q (show 0 < q from hq) (sub_pos.mp hqDen)
