-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.modificationS_process_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:32:17.641482+00:00
-- url     : https://prove2.me/submissions/9668b8ac-9424-4898-85dc-5ffc95602bf3

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (t : Kyprianou.Ch10.Time) :
    Measurable (fun ω => Kyprianou.Ch10.Draft.modProcessS Y t ω) := by
  have hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a} :=
    Kyprianou.Ch10.Draft.cadlagSkeleton_borel.2
  have hΦ : Measurable (skeletonS Y) := by
    apply measurable_pi_lambda
    intro q
    exact Y.measurable_coordinate q
  have hSet : MeasurableSet {ω | cadlagSkeleton (skeletonS Y ω)} := hS.preimage hΦ
  have hext : Measurable (fun ω => extS t (skeletonS Y ω)) := by
    show Measurable (fun ω => liminf (fun n => skeletonS Y ω (ratSeqS t n)) atTop)
    apply Measurable.liminf
    intro n
    exact (measurable_pi_apply (ratSeqS t n)).comp hΦ
  show Measurable (fun ω => if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0)
  exact Measurable.ite hSet hext measurable_const
