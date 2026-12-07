-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_chapter_eight_scale_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:50:48.538041+00:00
-- url     : https://prove2.me/submissions/e41d85f9-bb17-43f4-a781-1260548ecc50

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_d6.hex_eb.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_as_limit_of_integer_barriers
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (W : Time → ℝ) (V : ℝ → ℝ) (r : Time)
    (hmatch : ∀ y : ℝ, 0 ≤ y → V y = W y.toNNReal)
    (hRatio : Tendsto (fun a : ℝ => V (a - (x : ℝ)) / V a)
      atTop (𝓝 (Real.exp (-(r : ℝ) * (x : ℝ)))))
    (hFinite : ∀ n : ℕ,
      (Y.law x {w | populationSup Y w ≤ ((x+n : Time) : Mass)}).toReal =
      W ((x+n : Time)-x) / W (x+n)) :
    Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended ((r : Mass) * (x : Mass)) := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  have ha : Tendsto (fun n : ℕ => (x : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hseq := hRatio.comp ha
  have H (n : ℕ) : V ((x : ℝ) + n - (x : ℝ)) / V ((x : ℝ) + n) =
      W ((x+n : Time)-x) / W (x+n) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxa : (0 : ℝ) ≤ (x : ℝ) + n := add_nonneg x.coe_nonneg hn
    rw [hmatch _ (by linarith), hmatch _ hxa]
    rw [← NNReal.coe_natCast n]
    rw [← NNReal.coe_add, ← NNReal.coe_sub (le_add_of_nonneg_right zero_le)]
    simp only [Real.toNNReal_coe]
  have heq : (fun n : ℕ => (Y.law x {w | populationSup Y w ≤ ((x+n : Time) : Mass)}).toReal) =
      (fun a : ℝ => V (a - (x : ℝ)) / V a) ∘ (fun n : ℕ => (x : ℝ) + n) :=
    funext fun n => (hFinite n).trans (H n).symm
  have hProb := (ENNReal.continuousAt_toReal
    (measure_ne_top (Y.law x) {w | populationSup Y w < ⊤})).tendsto.comp
      (Kyprianou.Ch10.SupremumRepair.bounded_population_prob_as_limit_of_integer_barriers Y x)
  rw [show ENNReal.toReal ∘ (fun n : ℕ => Y.law x {w | populationSup Y w ≤ ((x+n : Time) : Mass)}) = _ from heq] at hProb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (by simp [Immigration.expNegExtended,ENNReal.mul_ne_top])).mp
  rw [tendsto_nhds_unique hProb hseq]
  simp only [Immigration.expNegExtended, if_neg (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
    ENNReal.toReal_mul, ENNReal.coe_toReal, neg_mul]
  exact (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm

