-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.early_clock_loss_ratio_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:35:38.739485+00:00
-- url     : https://prove2.me/submissions/95c9257d-597e-4631-a439-1439995d5af1

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Theorems.hex_66.hex_91.Thm_Kyprianou_Ch10_Bridges_integrated_clock_secant

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) μ)
    (x : Time) (hx : 0 < x) (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (ρ : ℝ)
    (hρ : Tendsto (fun q : Time => (q : ℝ) / (Φ q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ)) :
    Tendsto (fun q : Time =>
      (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) /
      (1 - Real.exp (-((Φ q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ((∫ w, (Z w : ℝ) ∂μ) / (x : ℝ) * ρ)) := by
  let G := fun q : Time => ∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ
  let F := fun q : Time => 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
  have hG := Kyprianou.Ch10.Bridges.integrated_clock_secant μ Z hZ hI
  have hF := (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero x).2.2.comp hΦ
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have H := (hG.div hF hxR.ne').mul hρ
  apply H.congr'
  have hΦ' := hΦ.eventually (eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0),hΦ'] with q hq hp
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0 : Time) < q from hq))
  have hpR : (0 : ℝ) < (Φ q : ℝ) := by exact_mod_cast (show (0 : Time) < Φ q from hp)
  have hp' : (Φ q : ℝ) ≠ 0 := hpR.ne'
  have hF' : F (Φ q) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos hpR hxR)))).ne'
  change ((G q / (q : ℝ)) / (F (Φ q) / (Φ q : ℝ))) * ((q : ℝ) / (Φ q : ℝ)) =
    G q / F (Φ q)
  field_simp
