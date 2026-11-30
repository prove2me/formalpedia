-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.unitMeshInterpolation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:06:58.375986+00:00
-- url     : https://prove2.me/submissions/98f909e4-f046-43b0-87cd-6f3c5e6572bb

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : NNReal → Real) (M : Nat → Real)
    (hM : Tendsto (fun n : Nat => M n / (n : Real)) atTop (nhds 0))
    (hB : ∀ (n : Nat) (t : NNReal), (n : NNReal) ≤ t →
      t ≤ (n + 1 : NNReal) → |f t - f n| ≤ M n) :
    (∀ a : Real, Tendsto (fun n : Nat => f n / (n : Real)) atTop (nhds a) →
      Tendsto (fun t : NNReal => f t / (t : Real)) atTop (nhds a)) ∧
    (Tendsto (fun n : Nat => f n / (n : Real)) atTop atTop →
      Tendsto (fun t : NNReal => f t / (t : Real)) atTop atTop) := by
  let n : NNReal → Nat := fun t => Nat.floor (t : Real)
  have hN : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k : NNReal)] with t ht
    exact Nat.le_floor (by exact_mod_cast ht)
  have hcoe : Tendsto (fun t : NNReal => (t : Real)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hinv := (tendsto_inv_atTop_zero.comp hcoe)
  have hfloor (t : NNReal) : (n t : Real) ≤ (t : Real) :=
    Nat.floor_le t.2
  have hceil (t : NNReal) : (t : Real) < (n t : Real) + 1 :=
    Nat.lt_floor_add_one (t : Real)
  have hp : ∀ᶠ t : NNReal in atTop, 0 < (t : Real) := by
    filter_upwards [eventually_ge_atTop (1 : NNReal)] with t ht
    exact_mod_cast (zero_lt_one.trans_le ht)
  have hn : ∀ᶠ t in atTop, 0 < n t :=
    (tendsto_atTop.1 hN 1).mono (fun _ h => h)
  let r : NNReal → Real := fun t => (n t : Real) / (t : Real)
  have hr : Tendsto r atTop (nhds 1) := by
    have hlow : Tendsto (fun t : NNReal => 1 - (t : Real)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : Real))).sub hinv
    refine hlow.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [hp] with t ht
      dsimp [r]
      rw [inv_eq_one_div, sub_div']
      · exact (div_le_div_iff_of_pos_right ht).2 (by linarith [hceil t])
      · exact ne_of_gt ht
    · filter_upwards [hp] with t ht
      exact (div_le_iff₀ ht).2 (by simpa using hfloor t)
  let e : NNReal → Real := fun t => (f t - f (n t)) / (t : Real)
  have hE : Tendsto e atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero e).2
    have hlim : Tendsto (fun t : NNReal => (M (n t) / (n t : Real)) * r t)
        atTop (nhds 0) := by
      simpa using (hM.comp hN).mul hr
    refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg (e t)) ?_ hlim
    filter_upwards [hp, hn] with t ht hnt
    have hh := hB (n t) t (by exact_mod_cast hfloor t)
      (by exact_mod_cast (hceil t).le)
    have hnr : (n t : Real) ≠ 0 := by exact_mod_cast (ne_of_gt hnt)
    dsimp [e, r]
    rw [abs_div, abs_of_pos ht]
    calc
      |f t - f (n t)| / (t : Real) ≤ M (n t) / (t : Real) :=
        div_le_div_of_nonneg_right hh ht.le
      _ = (M (n t) / (n t : Real)) * ((n t : Real) / (t : Real)) := by
        field_simp
  have heq : (fun t : NNReal => (f (n t) / (n t : Real)) * r t + e t) =ᶠ[atTop]
      (fun t : NNReal => f t / (t : Real)) := by
    filter_upwards [hp, hn] with t ht hnt
    have hnr : (n t : Real) ≠ 0 := by exact_mod_cast (ne_of_gt hnt)
    dsimp [r, e]
    field_simp
    <;> ring
  constructor
  · intro a ha
    have hlim := ((ha.comp hN).mul hr).add hE
    exact (by simpa using hlim : Tendsto _ atTop (nhds a)).congr' heq
  · intro ha
    apply tendsto_atTop.2
    intro B
    have hB' := tendsto_atTop.1 (ha.comp hN) (2 * (max B 0 + 1))
    have hr' := (tendsto_order.1 hr).1 (1/2 : Real) (by norm_num)
    have he' := (tendsto_order.1 hE).1 (-1 : Real) (by norm_num)
    filter_upwards [heq, hB', hr', he'] with t hEq hbt hrt het
    rw [← hEq]
    change 2 * (max B 0 + 1) ≤ f (n t) / (n t : Real) at hbt
    have hz : 0 ≤ f (n t) / (n t : Real) := by linarith [le_max_right B 0]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hrt.le), le_max_left B 0, le_max_right B 0]
