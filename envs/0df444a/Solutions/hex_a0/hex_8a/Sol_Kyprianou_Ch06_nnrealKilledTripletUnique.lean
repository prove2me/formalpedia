-- Prove2me | solution 1 for Kyprianou.Ch06.nnrealKilledTripletUnique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:44:21.905163+00:00
-- url     : https://prove2.me/submissions/7d552823-87e1-4de4-b86d-8ab25521e0c8

import Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Recover the killing rate, drift and jump measure from the positive real Laplace exponent. -/
theorem solution
    (k d k' d' : NNReal) (nu nu' : Measure NNReal)
    (hnu : nu {0} = 0)
    (hnu' : nu' {0} = 0)
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤)
    (hInt' : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu') < ⊤)
    (hEq : ∀ q : Real, 0 ≤ q →
      (k : Real) + (d : Real) * q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : Real))) ∂nu).toReal =
      (k' : Real) + (d' : Real) * q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : Real))) ∂nu').toReal) :
    k = k' ∧ d = d' ∧ nu = nu' := by
  have hk : k = k' := by
    exact_mod_cast (by simpa using hEq 0 le_rfl : (k:ℝ) = (k':ℝ))
  have hs := Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope k d nu hInt
  have hs' := Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope k' d' nu' hInt'
  have ht : Tendsto (fun q : ℝ => ((k : Real) + (d : Real) * q +
      (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : Real))) ∂nu).toReal) / q)
      atTop (nhds (d' : ℝ)) := by
    apply hs'.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    rw [hEq q hq]
  have hd : d = d' := by exact_mod_cast tendsto_nhds_unique hs ht
  refine ⟨hk,hd,?_⟩
  let G (q : ℝ) (y : NNReal) := ENNReal.ofReal (1 - Real.exp (-q * (y : Real)))
  have hG (q : ℝ) : Measurable (G q) := by fun_prop
  have hnonneg (q : ℝ) (hq : 0 ≤ q) (y : NNReal) :
      0 ≤ 1 - Real.exp (-q * (y:ℝ)) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) y.coe_nonneg))
  have hf (m : Measure NNReal)
      (hm : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂m) < ⊤)
      (q : ℝ) (hq : 0 ≤ q) : (∫⁻ y, G q y ∂m) < ⊤ := by
    have hb (y : NNReal) :
        G q y ≤ ENNReal.ofReal (max 1 q) * ENNReal.ofReal (min 1 (y:ℝ)) := by
      have hq1 : 0 ≤ max 1 q := zero_le_one.trans (le_max_left _ _)
      rw [← ENNReal.ofReal_mul hq1]
      apply ENNReal.ofReal_le_ofReal
      by_cases hy : (y:ℝ) ≤ 1
      · rw [min_eq_right hy]
        have h := Real.add_one_le_exp (-q * (y:ℝ))
        nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 q) y.coe_nonneg]
      · rw [min_eq_left (le_of_not_ge hy),mul_one]
        linarith [Real.exp_pos (-q*(y:ℝ)),le_max_left 1 q]
    apply lt_of_le_of_lt (lintegral_mono hb)
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
  have hJ (q : ℝ) (hq : 0 ≤ q) : (∫⁻ y, G q y ∂nu) = ∫⁻ y, G q y ∂nu' := by
    have h := hEq q hq
    rw [hk,hd] at h
    have hh : (∫⁻ y, G q y ∂nu).toReal = (∫⁻ y, G q y ∂nu').toReal := by
      dsimp [G]
      linarith
    have h1 := congrArg ENNReal.ofReal hh
    simpa only [ENNReal.ofReal_toReal (ne_of_lt (hf nu hInt q hq)),
      ENNReal.ofReal_toReal (ne_of_lt (hf nu' hInt' q hq))] using h1
  let W (m : Measure NNReal) := m.withDensity (G 1)
  have hW (m : Measure NNReal)
      (hm : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂m) < ⊤)
      (q : ℝ) (hq : 0 < q) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (-q*(y:ℝ))) ∂W m) =
        (∫⁻ y, G (q+1) y ∂m) - ∫⁻ y, G q y ∂m := by
    dsimp [W]
    rw [lintegral_withDensity_eq_lintegral_mul m (hG 1) (by fun_prop)]
    rw [← lintegral_sub (hG q) (ne_of_lt (hf m hm q hq.le))]
    · apply lintegral_congr
      intro y
      change G 1 y * ENNReal.ofReal (Real.exp (-q*(y:ℝ))) =
        G (q+1) y - G q y
      have hle : Real.exp (-(q+1)*(y:ℝ)) ≤ Real.exp (-q*(y:ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [y.coe_nonneg]
      dsimp only [G]
      rw [← ENNReal.ofReal_mul (hnonneg 1 zero_le_one y),
        ← ENNReal.ofReal_sub _ (hnonneg q hq.le y)]
      congr 1
      rw [show -(q+1)*(y:ℝ) = -1*(y:ℝ) + -q*(y:ℝ) by ring, Real.exp_add]
      ring
    · filter_upwards [] with y
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_left
      apply Real.exp_le_exp.mpr
      nlinarith [y.coe_nonneg]
  have hmcoe : Measurable (fun y : NNReal => (y:ℝ)) := by fun_prop
  have hmap : (W nu).map (fun y : NNReal => (y:ℝ)) =
      (W nu').map (fun y : NNReal => (y:ℝ)) := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro q hq
      rw [lintegral_map (by fun_prop) hmcoe,hW nu hInt q hq]
      exact lt_of_le_of_lt tsub_le_self (hf nu hInt (q+1) (by linarith))
    · intro q hq
      rw [lintegral_map (by fun_prop) hmcoe,lintegral_map (by fun_prop) hmcoe,
        hW nu hInt q hq,hW nu' hInt' q hq,hJ (q+1) (by linarith),hJ q hq.le]
  have he : W nu = W nu' := by
    have h := congrArg (fun m : Measure ℝ => m.map Real.toNNReal) hmap
    rw [Measure.map_map (by fun_prop) hmcoe,Measure.map_map (by fun_prop) hmcoe] at h
    have hid : (Real.toNNReal ∘ (fun y : NNReal => (y:ℝ))) = id := by
      funext y
      exact Real.toNNReal_coe
    simpa only [hid,Measure.map_id] using h
  have hinv (m : Measure NNReal) (hm : m {0} = 0) :
      (W m).withDensity (fun y => (G 1 y)⁻¹) = m := by
    apply withDensity_inv_same (hG 1)
    · have ha : ∀ᵐ y ∂m, y ≠ 0 := by simpa [ae_iff] using hm
      filter_upwards [ha] with y hy
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      apply sub_pos.mpr
      apply Real.exp_lt_one_iff.mpr
      have hy' : (0:NNReal) < y := pos_iff_ne_zero.mpr hy
      change -(1:ℝ) * (y:ℝ) < 0
      have hyR : 0 < (y:ℝ) := by exact_mod_cast hy'
      linarith
    · exact Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top)
  rw [← hinv nu hnu,he,hinv nu' hnu']
