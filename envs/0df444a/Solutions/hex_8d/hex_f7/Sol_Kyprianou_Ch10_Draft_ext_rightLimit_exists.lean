-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.ext_rightLimit_exists
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:59:50.454928+00:00
-- url     : https://prove2.me/submissions/5e4d8ecf-1fe3-4a6b-b8cf-41e3549f89e2

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution (a : ℚ≥0 → Kyprianou.Ch10.Mass) (ha : Kyprianou.Ch10.Draft.cadlagSkeleton a) (t : Kyprianou.Ch10.Time) :
    ∃ L : Kyprianou.Ch10.Mass, Tendsto (fun n => a (Kyprianou.Ch10.Draft.ratSeq t n)) atTop (𝓝 L) := by
  obtain ⟨g, hg, hga⟩ := ha
  refine ⟨g t, ?_⟩
  have hseq : Tendsto (fun n => ((ratSeq t n : ℚ≥0) : Time)) atTop (𝓝[Ici t] t) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeq_tendsto t)
    filter_upwards with n
    have hsp := (ratSeq_spec t n).1
    show t ≤ ((ratSeq t n : ℚ≥0) : Time)
    rw [← NNReal.coe_le_coe]
    exact_mod_cast le_of_lt hsp
  have hcomp : Tendsto (fun n => g ((ratSeq t n : ℚ≥0) : Time)) atTop (𝓝 (g t)) :=
    Tendsto.comp (hg t).1 hseq
  exact hcomp.congr (fun n => hga (ratSeq t n))
