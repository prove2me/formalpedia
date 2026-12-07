-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.modification_process_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:49:26.363349+00:00
-- url     : https://prove2.me/submissions/b84c1453-e2a8-426b-8ed8-53990a530deb

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a}) (t : Kyprianou.Ch10.Time) :
    Measurable (fun ω => Kyprianou.Ch10.Draft.modProcess Y t ω) := by
  have hΦ : Measurable (skeleton Y) := by
    apply measurable_pi_lambda
    intro q
    exact Y.measurable_coordinate q
  have hSet : MeasurableSet {ω | cadlagSkeleton (skeleton Y ω)} := hS.preimage hΦ
  have hext : Measurable (fun ω => ext t (skeleton Y ω)) := by
    show Measurable (fun ω => liminf (fun n => skeleton Y ω (ratSeq t n)) atTop)
    apply Measurable.liminf
    intro n
    exact (measurable_pi_apply (ratSeq t n)).comp hΦ
  show Measurable (fun ω => if cadlagSkeleton (skeleton Y ω) then ext t (skeleton Y ω) else 0)
  exact Measurable.ite hSet hext measurable_const
