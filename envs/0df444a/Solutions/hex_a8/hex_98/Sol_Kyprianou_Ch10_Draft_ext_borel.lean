-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.ext_borel
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:59:52.123552+00:00
-- url     : https://prove2.me/submissions/388fd9f0-1177-4ac4-afc4-90ddbbd91881

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution (t : Kyprianou.Ch10.Time) :
    Measurable (Kyprianou.Ch10.Draft.ext t) ∧ ∀ (a : ℚ≥0 → Kyprianou.Ch10.Mass), Kyprianou.Ch10.Draft.cadlagSkeleton a → ∀ g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass,
      ProbabilityTheory.IsCadlag g → (∀ q : ℚ≥0, g q = a q) → Kyprianou.Ch10.Draft.ext t a = g t := by
  constructor
  · show Measurable (fun a : ℚ≥0 → Mass => liminf (fun n => a (ratSeq t n)) atTop)
    exact Measurable.liminf (fun n => measurable_pi_apply (ratSeq t n))
  · intro a _ha g hg hga
    have hseq : Tendsto (fun n => ((ratSeq t n : ℚ≥0) : Time)) atTop (𝓝[Ici t] t) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeq_tendsto t)
      filter_upwards with n
      have hsp := (ratSeq_spec t n).1
      show t ≤ ((ratSeq t n : ℚ≥0) : Time)
      rw [← NNReal.coe_le_coe]
      exact_mod_cast le_of_lt hsp
    have hcomp : Tendsto (fun n => g ((ratSeq t n : ℚ≥0) : Time)) atTop (𝓝 (g t)) :=
      Tendsto.comp (hg t).1 hseq
    have hlim : Tendsto (fun n => a (ratSeq t n)) atTop (𝓝 (g t)) :=
      hcomp.congr (fun n => hga (ratSeq t n))
    show liminf (fun n => a (ratSeq t n)) atTop = g t
    exact hlim.liminf_eq
