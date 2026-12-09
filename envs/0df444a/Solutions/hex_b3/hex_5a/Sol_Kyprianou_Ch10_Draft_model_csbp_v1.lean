-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.model_csbp_v1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T12:53:07.506547+00:00
-- url     : https://prove2.me/submissions/9c161f70-4b90-44ff-9b86-9290ac10f943

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_7a.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_theorem_10_2_measurable_killing_v2

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal

/-- The forward-Lamperti CSBP carrier of Kyprianou (2006), Chapter 10, in the
interface this campaign shares with the donor's own definition module
(`Definitions.Def_Kyprianou_Ch10_Core04`), so no interface bridging is
needed.

The content of this card is the Proved donor
`Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2`
(`7ae1be5d-32bd-56fd-8037-a3cf9b691b27`), applied at its first
conjunct: a measurable killing clock turns the four Levy and killing
hypotheses into a CSBP with branching, path Markov, cadlag paths, an
identified mechanism, the laws agreeing with X, and the paths equal to
`lampertiForward X kill`.

WHAT DOES NOT TRANSPLANT.  `Measurable kill` is a hypothesis, not a
theorem: the published model excludes the Vitali alternative of Theorem 10.2
by ASSUMING the killing clock is measurable, not by exhibiting a Vitali set.
This card therefore cannot be used to refute any unconditional statement, and
every card built on it carries that asymmetry in its own natural-language
statement. -/
theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
      (kill : Ω → Mass) (T : Mechanism.Parameters),
      Measurable kill →
      Levy.HasLevyLaw X →
      IndependentKilling X kill →
      HasKilledLaplaceExponent X kill T →
      (∀ x : Time, 0 < x →
        Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing) →
      (∃ Y : CSBPRaw Ω,
        HasBranching Y ∧ HasPathMarkov Y ∧ HasCadlagPaths Y ∧
        HasIdentifiedMechanism Y T ∧
        (∀ x : Time, 0 < x → Y.law x = X.law (x : ℝ)) ∧
        (∀ x : Time, 0 < x →
          (∀ᵐ ω ∂ X.law (x : ℝ),
            ∀ t : Time, Y.process t ω = lampertiForward X kill ω t))) := by
  intro Ω inst X kill T hmeas hLevy hInd hExp hKill
  exact (Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2
    Ω inst X kill T).1 hmeas hLevy hInd hExp hKill
