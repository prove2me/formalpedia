-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_11
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T16:10:17.110396+00:00
-- url     : https://prove2.me/submissions/a1de60e1-74a2-422a-9d6a-57c8ca3b970b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

/-- The first revision of the Lemma 10.11 obligation is the second revision read at the
    whole space. The tilt clause of a candidate law determines its total mass; that mass is
    the mass of the finite-time alive law, whose critical/subcritical dichotomy is exactly
    the conclusion of the second revision, which is already Proved on the platform. -/
theorem round26_lemma10_11_of_V2
    {Ω : Type} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hV2 : Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T) :
    Kyprianou.Ch10.StageDConditioning.lemma10_11_source_type X T := by
  intro hLevy hKilled hKilling hSlope x hx C hOrig hTilt
  have hV2x := hV2 hLevy hKilled hKilling hSlope x 1 hx (by norm_num)
  have hUniv : C.tilted Set.univ =
      Kyprianou.Ch10.StageDConditioning.levyAliveLawAt X x 1 univ := by
    have ht := hTilt (1 : Time) Set.univ (by norm_num) (by
      letI : MeasurableSpace Ω := C.filtration (1 : Time)
      exact MeasurableSet.univ)
    simpa [Kyprianou.Ch10.StageDConditioning.levyAliveLawAt] using ht
  rw [hUniv]
  exact hV2x

theorem solution : Kyprianou.Ch10.StageD1Certificates.certLemma10_11 := by
  intro Ω m X T
  exact round26_lemma10_11_of_V2 X T (Kyprianou.Ch10.result_10_11_v2 Ω m X T)
