-- Prove2me | solution 1 for Metric.HasCoveringExponent.coveringNumber_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:24:44.283461+00:00
-- url     : https://prove2.me/submissions/1ef133fb-17e3-4364-8528-4cadcb201379

import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000
import Theorems.hex_f4.hex_18.Thm_Metric_HasCoveringExponent_coveringNumber_lt_top

open Metric
open scoped ENNReal NNReal

theorem solution {T : Type*} [PseudoEMetricSpace T] {A : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}
    (h : HasCoveringExponent A c d) (hε_ne : ε ≠ 0) (hc : c ≠ ∞) (hd : 0 ≤ d) :
    coveringNumber ε A ≠ ⊤ :=
  ne_of_lt (Metric.HasCoveringExponent.coveringNumber_lt_top h hε_ne hc hd)
