-- Prove2me | solution 1 for BookProof.QgTimeStepping.exists_domain_two_approx
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T06:09:36.403319+00:00
-- url     : https://prove2.me/submissions/5b9ac3cd-7557-4138-b06d-df9f4e83d2b9

-- Generated from ChapterQgTimeStepping.lean — theorem BookProof.QgTimeStepping.exists_domain_two_approx
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Mathlib
import Definitions.hex_a2.hex_b7.Def_ChapterQgTimeStepping
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
open BookProof.QgTimeStepping



open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgOuterFockCoreFL BookProof.QgTruncationResolvent

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : UnboundedSelfAdjoint H)
open BookProof.QgTimeStepping in
theorem solution (v : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ x : T.domain, T.op x ∈ T.domain ∧ ‖v - (x : H)‖ < eps := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (T.jn_tendsto v) eps heps
  set n : ℝ := (N : ℝ) + 1 with hn
  have hn0 : n ≠ 0 := by positivity
  have hn0' : -n ≠ 0 := neg_ne_zero.mpr hn0
  set y : T.domain := T.res (-n) v
  set z : T.domain := T.res n (y : H)
  refine ⟨((n : ℂ) ^ 2) • z, ?_, ?_⟩
  · rw [map_smul, T.op_res hn0 (y : H)]
    refine T.domain.smul_mem _ (T.domain.add_mem y.2 (T.domain.smul_mem _ z.2))
  · have h := hN N le_rfl
    rw [dist_comm, dist_eq_norm] at h
    have e : ((((n : ℂ) ^ 2) • z : T.domain) : H) = T.jn ((N : ℝ) + 1) v := by
      rw [T.jn_apply]; rfl
    rw [e]; exact h
