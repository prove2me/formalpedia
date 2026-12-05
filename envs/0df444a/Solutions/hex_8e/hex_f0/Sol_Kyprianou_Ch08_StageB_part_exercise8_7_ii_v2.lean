-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_7_ii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:00:48.597022+00:00
-- url     : https://prove2.me/submissions/7411fc06-7504-4c51-a8e5-8c4793b9ec04

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_c2.hex_bf.Thm_Kyprianou_Ch08_StageB_positive_discount_noncritical_overshoot
import Theorems.hex_f5.hex_c8.Thm_Kyprianou_Ch08_StageB_esscher_discount_coefficient_right_limit
import Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_source
import Theorems.hex_0f.hex_a4.Thm_Kyprianou_Ch08_StageB_scaleWeightedIntervalRightContinuousV1
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution : exercise8_7_ii := by
  intro Ω m P hP D ψ W hψ hW x c p hx hc hp
  dsimp only
  let J (a : ℝ) := ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W a y
  let L (a : ℝ) := ∫ w, downEsscherPayoff D.X a c x w ∂P
  let C := esscherDownCoefficient ψ c p
  let R (a : ℝ) := Real.exp (c*x)*(1+(a-ψ c)*J a)
  let K := fun h : ℝ => (h+p-ψ c)/(Phi ψ (h+p)-c)
  have hId : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hShiftN : Tendsto (fun h : ℝ => h+p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [zero_add] using hId.add (tendsto_const_nhds (x := p))
  have hShift : Tendsto (fun h : ℝ => h+p) (𝓝[>] (0 : ℝ)) (𝓝[>] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hShiftN,?_⟩
    filter_upwards [hPos] with h hh
    change p < h+p
    linarith
  obtain ⟨hK,hExists⟩ := esscher_discount_coefficient_right_limit Ω P D ψ hψ p c hp
  change Tendsto K (𝓝[>] (0:ℝ)) (𝓝 C) at hK
  have hJ : Tendsto (fun h : ℝ => J (h+p)) (𝓝[>] (0:ℝ)) (𝓝 (J p)) :=
    (scaleWeightedIntervalRightContinuousV1 ψ W hW x c p hx hc hp).comp hShift
  have hWlim : Tendsto (fun h : ℝ => W (h+p) x) (𝓝[>] (0:ℝ)) (𝓝 (W p x)) := by
    obtain ⟨B,hB,hEq⟩ := source_result8_3_v2 ψ W hW x hx.le
    have hb := (Complex.continuous_re.comp (hB.continuous.comp Complex.continuous_ofReal)).continuousAt (x := p)
    have hBlim : Tendsto (fun h : ℝ => (B ((h+p : ℝ) : ℂ)).re) (𝓝[>] (0 : ℝ))
        (𝓝 (W p x)) := by
      have he : (B (p : ℂ)).re = W p x := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (hEq p hp)
      simpa only [Function.comp_def,he] using hb.tendsto.comp hShiftN
    refine hBlim.congr' ?_
    filter_upwards [hPos] with h hh
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hEq (h+p) (by linarith))
  have hL : Tendsto (fun h : ℝ => L (h+p)) (𝓝[>] (0:ℝ)) (𝓝 (L p)) := by
    have h := (overshoot_transform_regularity_source Ω P D ψ hψ x).2 c hc p hp
    have hF : Tendsto (fun h : ℝ => h+p) (𝓝[>] (0:ℝ)) (𝓝[Ici 0] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hShiftN,?_⟩
      filter_upwards [hPos] with h hh
      change 0 ≤ h+p
      linarith
    exact h.tendsto.comp hF
  have hR : Tendsto (fun h : ℝ => R (h+p)) (𝓝[>] (0:ℝ)) (𝓝 (R p)) :=
    ((hShiftN.sub tendsto_const_nhds).mul hJ).const_add 1 |>.const_mul (Real.exp (c*x))
  have hRight : Tendsto (fun h : ℝ => L (h+p)) (𝓝[>] (0:ℝ)) (𝓝 (R p-C*W p x)) := by
    refine (hR.sub (hK.mul hWlim)).congr' ?_
    have hSmall : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h+p ≠ ψ c := by
      by_cases he : p = ψ c
      · filter_upwards [hPos] with h hh
        intro hEq
        linarith
      · have hx : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h+p ∈ ({ψ c} : Set ℝ)ᶜ :=
          hShiftN.eventually (isOpen_compl_singleton.mem_nhds (by simpa using he))
        exact hx
    filter_upwards [hPos,hSmall] with h hh hne
    exact (positive_discount_noncritical_overshoot Ω P D ψ hψ W hW x c (h+p) hx hc
      (by linarith) hne).symm
  refine ⟨?_,hExists⟩
  have hEq := tendsto_nhds_unique hL hRight
  change L p = _
  rw [hEq]
  dsimp only [R,J,C,Zscale,tiltedScale]
  have hh : Real.exp (c*x) * Real.exp (-c*x) = 1 := by
    rw [← Real.exp_add, show c*x + -c*x = 0 by ring, Real.exp_zero]
  calc
    _ = Real.exp (c*x) * (1+(p-ψ c)*(∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)) -
        (Real.exp (c*x)*Real.exp (-c*x)) * esscherDownCoefficient ψ c p * W p x := by rw [hh,one_mul]
    _ = _ := by ring
