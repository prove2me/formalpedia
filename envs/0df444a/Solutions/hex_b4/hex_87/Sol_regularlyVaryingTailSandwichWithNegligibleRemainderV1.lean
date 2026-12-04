-- Prove2me | solution 1 for regularlyVaryingTailSandwichWithNegligibleRemainderV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:17:34.43298+00:00
-- url     : https://prove2.me/submissions/1c3da27c-0099-4829-b56c-0b69e1393dcd

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (R A L H : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hA : Tendsto (fun x : Real => A x / R x) atTop (nhds (1 : Real)))
    (hL : ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)))
    (hLo : ∀ᶠ x : Real in atTop, A x ≤ H x)
    (hHi : ∀ s : Real, 0 < s → s < 1 →
      ∀ᶠ x : Real in atTop, H x ≤ A (s*x) + L ((1-s)*x)) :
    Tendsto (fun x : Real => H x / R x) atTop (nhds (1 : Real)) := by
  obtain ⟨hRp,hRs⟩ := hR
  apply tendsto_order.2
  constructor
  · intro a ha
    have h := hA.eventually (Ioi_mem_nhds ha)
    filter_upwards [h,hLo,eventually_gt_atTop (0 : Real)] with x hx hlox hxpos
    exact (show a < A x / R x from hx).trans_le (div_le_div_of_nonneg_right hlox (hRp x hxpos).le)
  · intro b hb
    have hc : ContinuousAt (fun s : ℝ => s ^ rho) 1 := by
      apply Real.continuousAt_rpow_const
      norm_num
    have hNear : {s : Real | s ^ rho < b} ∈ nhds (1 : Real) := by
      have hc' : Tendsto (fun s : ℝ => s ^ rho) (nhds 1) (nhds ((1:ℝ)^rho)) := hc
      have he : (1:ℝ)^rho < b := by simpa using hb
      exact hc'.eventually (Iio_mem_nhds he)
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hNear
    let delta := min (e/2) (1/2 : Real)
    have hdp : 0 < delta := lt_min (by linarith) (by norm_num)
    have hdhalf : delta ≤ 1/2 := min_le_right _ _
    let s := 1 - delta
    have hsp : 0 < s := by dsimp [s]; linarith
    have hsl : s < 1 := by dsimp [s]; linarith
    have hsb : s ^ rho < b := by
      apply hball
      change dist s 1 < e
      rw [Real.dist_eq]
      have hh : s - 1 = -delta := by dsimp [s]; ring
      rw [hh,abs_neg,abs_of_pos hdp]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs : Tendsto (fun x : Real => s * x) atTop atTop := by
      simpa using tendsto_id.const_mul_atTop hsp
    have ha := (hA.comp hs).mul (hRs s hsp)
    rw [one_mul] at ha
    have hscaled : Tendsto (fun x => A (s*x) / R x) atTop (nhds (s ^ rho)) := by
      apply ha.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      change (A (s*x) / R (s*x)) * (R (s*x) / R x) = A (s*x) / R x
      field_simp [ne_of_gt (hRp _ (mul_pos hsp hx)),ne_of_gt (hRp x hx)]
    have hsum := hscaled.add (hL s hsp hsl)
    rw [add_zero] at hsum
    have hE := hsum.eventually_lt_const hsb
    filter_upwards [hE,hHi s hsp hsl,eventually_gt_atTop (0 : Real)] with x hEx hx hxp
    calc
      H x / R x ≤ (A (s*x) + L ((1-s)*x)) / R x :=
        div_le_div_of_nonneg_right hx (hRp x hxp).le
      _ = A (s*x) / R x + L ((1-s)*x) / R x := add_div _ _ _
      _ < b := hEx
