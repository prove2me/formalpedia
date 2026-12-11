-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesTailPolicyMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:25.857486+00:00
-- url     : https://prove2.me/submissions/76e294be-1050-4193-8b19-2c7ec1b07f2d

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution (A : ℝ≥0→ℝ) (hA : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ≥0) (hT : 0 < T) :
    let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
    let B (s : ℝ≥0) := A (T+s)-l
    Monotone B ∧ 0 ≤ B 0 ∧ (∀ t, ContinuousWithinAt B (Ici t) t) ∧
      (pathMeasure A).restrict (Ici (T:ℝ)) = (pathMeasure B).map (fun s => (T:ℝ)+s) := by
  dsimp only
  let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
  let B (s : ℝ≥0) := A (T+s)-l
  obtain ⟨U,hU0,hU,hUa⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA ha hc
  have he : l = leftLim U (T:ℝ) := Mata2024.Bridges.stieltjesCoordinateLeftLimit U A hU _
    (by exact_mod_cast hT)
  have hB : Monotone B := fun a b h => sub_le_sub_right (hA (add_le_add_right h _)) _
  have hb : 0 ≤ B 0 := by
    change 0 ≤ A (T+0)-l
    rw [add_zero,he,← hU T]
    exact sub_nonneg.mpr (U.mono.leftLim_le le_rfl)
  have hBc (s : ℝ≥0) : ContinuousWithinAt B (Ici s) s := by
    have H : ContinuousWithinAt (fun t : ℝ≥0 => T+t) (Ici s) s :=
      continuousWithinAt_const.add continuousWithinAt_id
    have hmap : MapsTo (fun t : ℝ≥0 => T+t) (Ici s) (Ici (T+s)) :=
      fun t ht => add_le_add_right ht T
    have HA : ContinuousWithinAt (fun t : ℝ≥0 => A (T+t)) (Ici s) s :=
      (hc (T+s)).comp H hmap
    exact HA.sub continuousWithinAt_const
  refine ⟨hB,hb,hBc,?_⟩
  obtain ⟨V,hV0,hV,hVa⟩ := Noba2021.Bridges.policyRegulatorStieltjes B hB hb hBc
  have hBot : Tendsto V atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx using (hV0 x hx).symm
  rw [← hUa,← hVa]
  have hUbot : Tendsto U atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx using (hU0 x hx).symm
  refine Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ → Set ℝ))
    (fun n : ℕ => Iic (n:ℝ)) (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
    (by ext t; simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]; exact exists_nat_ge t)
    (fun n => mem_range_self (n:ℝ)) ?_ ?_
  · intro n
    exact ne_top_of_le_ne_top (by rw [U.measure_Iic hUbot]; exact ENNReal.ofReal_ne_top)
      (Measure.restrict_le_self (Iic (n:ℝ)))
  rintro _ ⟨t,rfl⟩
  rw [Measure.restrict_apply measurableSet_Iic,Measure.map_apply (show Measurable (fun s : ℝ => (T:ℝ)+s) from measurable_const.add measurable_id) measurableSet_Iic]
  have hpre : (fun s : ℝ => (T:ℝ)+s) ⁻¹' Iic t = Iic (t-(T:ℝ)) := by ext s; simp
  rw [hpre,V.measure_Iic hBot,sub_zero]
  by_cases ht : (T:ℝ) ≤ t
  · have hpos : 0 ≤ t-(T:ℝ) := sub_nonneg.mpr ht
    have H := hV (t-(T:ℝ)).toNNReal
    rw [Real.coe_toNNReal _ hpos] at H
    rw [H,show Iic t ∩ Ici (T:ℝ) = Icc (T:ℝ) t by ext; simp [and_comm],U.measure_Icc]
    have H₂ := hU (T+(t-(T:ℝ)).toNNReal)
    rw [NNReal.coe_add,Real.coe_toNNReal _ hpos,add_sub_cancel] at H₂
    simp only [B,he,← H₂]
  · have ht' : t < (T:ℝ) := lt_of_not_ge ht
    have hpos : t-(T:ℝ) < 0 := sub_neg.mpr ht'
    rw [hV0 _ hpos,ENNReal.ofReal_zero]
    have H : Iic t ∩ Ici (T:ℝ) = ∅ := by
      ext s
      simp only [mem_inter_iff,mem_Iic,mem_Ici,mem_empty_iff_false,iff_false]
      exact fun h => ht'.not_ge (h.2.trans h.1)
    rw [H,measure_empty]
