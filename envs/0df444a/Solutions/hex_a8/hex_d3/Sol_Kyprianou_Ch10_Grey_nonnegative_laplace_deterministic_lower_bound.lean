-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.nonnegative_laplace_deterministic_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:17:22.036168+00:00
-- url     : https://prove2.me/submissions/ea1bd1c6-3b15-4e7b-a02d-950ab36efec9

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (P : Measure Mass) (a : Time)
    (hL : ∀ q : Time, (∫⁻ z, expNegMass q z ∂P) ≤ ENNReal.ofReal (Real.exp (-((q : ℝ)*(a : ℝ))))) :
    ∀ᵐ z ∂P, (a : Mass) ≤ z := by
  have hSmall (b : Time) (hb : b < a) : P (Iic (b : Mass)) = 0 := by
    have hB (q : Time) :
        P (Iic (b : Mass)) ≤ ENNReal.ofReal (Real.exp ((q : ℝ)*((b : ℝ)-(a : ℝ)))) := by
      let c := ENNReal.ofReal (Real.exp (-((q : ℝ)*(b : ℝ))))
      have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have he : ENNReal.ofReal (Real.exp ((q : ℝ)*((b : ℝ)-(a : ℝ)))) =
          ENNReal.ofReal (Real.exp (-((q : ℝ)*(a : ℝ)))) / c := by
        apply (ENNReal.eq_div_iff hc ENNReal.ofReal_ne_top).mpr
        dsimp [c]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        congr 2
        ring
      rw [he]
      apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [mul_comm,← setLIntegral_const,← lintegral_indicator measurableSet_Iic]
      refine (lintegral_mono (g := expNegMass q) fun z => ?_).trans ?_
      · by_cases hz : z ≤ (b : Mass)
        · rw [indicator_of_mem (show z ∈ Iic (b : Mass) from hz)]
          have hzt : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hz
          have hzR := ENNReal.toReal_mono ENNReal.coe_ne_top hz
          unfold expNegMass
          rw [if_neg hzt]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          exact neg_le_neg (mul_le_mul_of_nonneg_left (by simpa using hzR) q.coe_nonneg)
        · rw [indicator_of_notMem (show z ∉ Iic (b : Mass) from hz)]
          exact zero_le
      · exact hL q
    have hNeg : (b : ℝ)-(a : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast hb)
    have hCast : Tendsto ((↑) : Time → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (hCast.atTop_mul_const_of_neg hNeg))
    have hh : Tendsto (fun q : Time => ENNReal.ofReal (Real.exp ((q : ℝ)*((b : ℝ)-(a : ℝ)))))
        atTop (nhds 0) := by simpa [Function.comp_def] using H
    exact le_antisymm (ge_of_tendsto hh (Eventually.of_forall hB)) zero_le
  let S := {r : ℚ | 0 ≤ r ∧ (r : ℝ) < (a : ℝ)}
  have hUnion : {z : Mass | z < (a : Mass)} = ⋃ r : S, Iic ((Real.toNNReal (r.1 : ℝ)) : Mass) := by
    ext z
    constructor
    · intro hz
      have hzT : z ≠ ⊤ := hz.trans_le le_top |>.ne
      have hzR : z.toReal < (a : ℝ) := by simpa using ENNReal.toReal_strict_mono ENNReal.coe_ne_top hz
      obtain ⟨r,hr,ha⟩ := exists_rat_btwn hzR
      have hr0 : 0 ≤ (r : ℝ) := ENNReal.toReal_nonneg.trans hr.le
      have hrQ : (0 : ℚ) ≤ r := by exact_mod_cast hr0
      refine mem_iUnion.mpr ⟨⟨r,hrQ,ha⟩,?_⟩
      rw [mem_Iic,← ENNReal.coe_toNNReal hzT,ENNReal.coe_le_coe,← NNReal.coe_le_coe,
        ENNReal.coe_toNNReal_eq_toReal,Real.coe_toNNReal _ hr0]
      exact hr.le
    · intro hz
      obtain ⟨r,hr⟩ := mem_iUnion.mp hz
      refine hr.trans_lt (ENNReal.coe_lt_coe.mpr ?_)
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (by exact_mod_cast r.2.1)]
      exact r.2.2
  rw [ae_iff,show {z : Mass | ¬ (a : Mass) ≤ z} = {z : Mass | z < (a : Mass)} by ext; simp, hUnion]
  apply measure_iUnion_null_iff.mpr
  intro r
  apply hSmall
  rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (by exact_mod_cast r.2.1)]
  exact r.2.2
