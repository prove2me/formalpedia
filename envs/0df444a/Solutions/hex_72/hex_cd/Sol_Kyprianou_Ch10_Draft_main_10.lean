-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-11T05:24:17.454827+00:00
-- url     : https://prove2.me/submissions/df38d046-244d-409e-9d6b-d5fbeea35d62

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_a0.hex_54.Thm_Kyprianou_Ch10_Draft_result_10_6_refuted

set_option autoImplicit false

/-- DISPROOF of the card `Kyprianou.Ch10.Draft.main_10`
(`72cd8f99-ac37-45ae-9acd-41c15d65c1d5`, TITLE "Complete Chapter 10: all thirteen results
and three whole exercises").

The card's proposition is the literal sixteen-obligation conjunction
`certTheorem10_1 ∧ certTheorem10_2 ∧ certTheorem10_3 ∧ certTheorem10_5 ∧ certCorollary10_6
∧ certTheorem10_7 ∧ certCorollary10_8 ∧ certCorollary10_9 ∧ StageE1.theorem10_10_corrected_coupled_source_type
∧ certLemma10_11 ∧ certTheorem10_12 ∧ certLemma10_13 ∧ certLemma10_14 ∧ certExercise10_1
∧ certExercise10_2 ∧ certExercise10_3`.

It is FALSE, and it is false for at least three independent reasons, each of them a Proved
platform theorem:

* slot 5, `certCorollary10_6`, is refuted by
  `Kyprianou.Ch10.Draft.result_10_6_refuted` (`a05461ab-ebc4-5ad5-871c-d0bff955c9e4`, Proved);
* slot 7, `certCorollary10_8`, is refuted by
  `Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample` (`638c15b7`, Proved);
* slot 8, `certCorollary10_9`, is refuted by
  `Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample` (`9a4261b0`, Proved);
* slot 15, `certExercise10_2`, is already Disproved on the platform (`cf26e66d`).

The proof below uses the slot-5 failure only.  Projection path: `∧` is right-associative, so
the goal is `And A (And B (And C (And D (And E ...))))` and the fifth conjunct
`certCorollary10_6` is reached by `h.2.2.2.2.1` -- the same path used by the platform's own
`chapterTenMain_implies_certCorollary10_6`
(`local/Definitions/Def_Kyprianou_Ch10_Core05.lean:60-63`), whose parent
`chapterTenMainResults` has the identical first eight conjuncts in the identical order. -/
theorem solution :
    ¬ (Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 ∧
      Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
      Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
      Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
      Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 ∧
      Kyprianou.Ch10.StageD1Certificates.certTheorem10_7 ∧
      Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 ∧
      Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 ∧
      Kyprianou.Ch10.StageE1.theorem10_10_corrected_coupled_source_type ∧
      Kyprianou.Ch10.StageD1Certificates.certLemma10_11 ∧
      Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
      Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
      Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
      Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
      Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
      Kyprianou.Ch10.StageD1Certificates.certExercise10_3) := by
  intro h
  have h6 : Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := h.2.2.2.2.1
  exact Kyprianou.Ch10.Draft.result_10_6_refuted h6
