-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.reverse_cadlag_modification
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T08:33:09.7975+00:00
-- url     : https://prove2.me/submissions/1ac4aa5c-3baf-4281-8a8a-c4b88bbd4917

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_fc.hex_e2.Thm_Kyprianou_Ch10_Draft_reverse_cadlag_modification_proof
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- R1 (O1 repair): cadlag modification of an a.s.-cadlag CSBP.
Every CSBP Y with branching, path-Markov, a.s. cadlag paths and identified
mechanism T has a modification Y' : CSBPRaw Ω with the same laws, whose
paths are right-continuous at every time for every ω, which keeps the
branching / path-Markov / identified-mechanism packages, and whose
lampertiReverse values agree with Y's almost surely under each law.
The construction is the rational-skeleton construction (G1,
Draft.reverse_cadlag_modification_proof): take the rational skeleton
Φ ω = (Y.process q ω) for q in ℚ≥0; if Φ ω extends to a cadlag function,
Y' at time t is the rational right-limit extension of Φ ω at t, and
otherwise Y' is 0. On any cadlag path the extension equals the path
pointwise, so the a.e. cadlag set carries the agreement. The set S of
cadlag skeletons is Borel by the TC''' criterion (two-clustering, countable
separation, rational right-continuity). Left limits are not needed. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
        ∃ Y' : Kyprianou.Ch10.CSBPRaw Ω,
          (∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x) ∧
          (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
            Tendsto (fun s : Kyprianou.Ch10.Time => Y'.process s ω)
              (nhdsWithin t (Set.Ici t)) (nhds (Y'.process t ω))) ∧
          Kyprianou.Ch10.HasBranching Y' ∧
          Kyprianou.Ch10.HasPathMarkov Y' ∧
          Kyprianou.Ch10.HasIdentifiedMechanism Y' T ∧
          (∀ x : Kyprianou.Ch10.Time, ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
            Kyprianou.Ch10.lampertiReverse Y' ω t =
              Kyprianou.Ch10.lampertiReverse Y ω t) := by
  intro Ω m Y T hBr hPM hCad hMech
  letI : MeasurableSpace Ω := m
  exact Kyprianou.Ch10.Draft.reverse_cadlag_modification_proof Ω m Y T hBr hPM hCad hMech
