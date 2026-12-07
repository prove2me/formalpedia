-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.dyadic_occupation_lower_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:15:16.682012+00:00
-- url     : https://prove2.me/submissions/fe9ef3d6-9e6b-487a-b3cf-0485d1e245c7

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_c9.hex_d7.Thm_Kyprianou_Ch10_Grey_right_mesh_occupation_lower_fatou
import Theorems.hex_31.hex_b2.Thm_Kyprianou_Ch10_Grey_right_ceiling_mesh_occupation
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (F : Time → Mass) (hRC : ∀ s : Time,
    Tendsto F (nhdsWithin s (Ici s)) (nhds (F s))) (H : ℕ) :
    (∫⁻ s in Ioc (0 : ℝ) (H : ℝ), F s.toNNReal ∂volume) ≤
      liminf (fun n : ℕ =>
        ENNReal.ofReal ((2 : ℝ)^n)⁻¹ *
          ∑ i ∈ Finset.range (H*2^n), F (((i+1 : ℕ) : Time)/(2 : Time)^n)) atTop := by
  let J := fun (n : ℕ) (s : ℝ) => Nat.ceil ((s.toNNReal : ℝ)*(2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time)/(2 : Time)^n
  let g := fun (n : ℕ) (s : ℝ) => d n (J n s)
  have hm (n : ℕ) : Measurable (fun s : ℝ => F (g n s)) := by
    have hJ : Measurable (J n) := Nat.measurable_ceil.comp
      ((NNReal.continuous_coe.measurable.comp measurable_real_toNNReal).mul_const _)
    exact (measurable_of_countable (fun k : ℕ => F (d n k))).comp hJ
  have hg (s : ℝ) (_ : s ∈ Ioc (0 : ℝ) (H : ℝ)) :
      Tendsto (fun n => g n s) atTop (nhdsWithin s.toNNReal (Ici s.toNNReal)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s.toNNReal,
      Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal s.toNNReal)⟩
  refine (right_mesh_occupation_lower_fatou F hRC (H : ℝ) g hm hg).trans_eq ?_
  congr 1
  funext n
  let h : ℝ := ((2 : ℝ)^n)⁻¹
  have hh : 0 < h := inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ)<2) n)
  have hH : ((H*2^n : ℕ) : ℝ)*h = (H : ℝ) := by
    push_cast
    dsimp [h]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
  have hs : (∫⁻ s in Ioc (0 : ℝ) (H : ℝ), F (g n s) ∂volume) =
      ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), F (d n ⌈s/h⌉₊) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change F (d n (J n s)) = F (d n ⌈s/h⌉₊)
    apply congrArg (fun k => F (d n k))
    dsimp [J,h]
    rw [max_eq_left hs.1.le, div_inv_eq_mul]
  rw [hs, ← hH]
  exact right_ceiling_mesh_occupation (fun k => F (d n k)) h hh (H*2^n)
