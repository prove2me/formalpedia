-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.mh_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:19.763329+00:00
-- url     : https://prove2.me/submissions/889686d6-bfc8-4312-926f-96556d43b336

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution (r : ℤ) : IsMultiHomog (C r : MRing ι) 0 := by
  classical
  intro m hm k
  have h0 : m = 0 := by
    by_contra h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm h)] at hm
    exact hm rfl
  subst h0
  simp
end MultiProjectiveCoordinates.Val
