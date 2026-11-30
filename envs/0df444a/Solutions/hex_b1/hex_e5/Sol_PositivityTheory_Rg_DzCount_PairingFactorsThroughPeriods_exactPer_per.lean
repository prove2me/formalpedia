-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods.exactPer_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:45:51.297912+00:00
-- url     : https://prove2.me/submissions/b2b3ce93-8334-4716-ad62-c6ed507fdb63

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_a1.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods
namespace PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods
theorem _root_.solution {q n : ℕ} {z : ℂ} (h : ExactPer q n z) : z ^ q ^ n = z := by
  unfold ExactPer at h
  exact h.2.1
end PositivityTheory.Rg.DzCount.PairingFactorsThroughPeriods
