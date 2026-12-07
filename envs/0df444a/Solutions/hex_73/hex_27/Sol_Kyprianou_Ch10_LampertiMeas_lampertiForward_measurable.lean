-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiMeas.lampertiForward_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:24:13.563009+00:00
-- url     : https://prove2.me/submissions/90294868-6485-4168-b117-c31d70bc01a6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_8c.Thm_Kyprianou_Ch10_LampertiMeas_lampertiForward_coordinate_measurable

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The full forward Lamperti path encoding is measurable, given a measurable
killing time: this is the measurability clause of the source Theorem 10.2. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hk : Measurable kill) :
    Measurable (fun ω => fun t : Time => lampertiForward X kill ω t) :=
  measurable_pi_lambda _ (fun t =>
    Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable X kill hX hk t)
