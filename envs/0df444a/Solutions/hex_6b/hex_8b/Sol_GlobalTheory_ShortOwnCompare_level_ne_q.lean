-- Prove2me | solution 1 for GlobalTheory.ShortOwnCompare.level_ne_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:59:29.05086+00:00
-- url     : https://prove2.me/submissions/45d3ab23-c97a-488e-81dd-ef8f0043a948

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
import Definitions.hex_a7.hex_49.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OwnPrimeIntegralOfBqd
import Definitions.hex_60.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelNeQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortOwnCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {D : D7}
namespace GlobalTheory.ShortOwnCompare
theorem _root_.solution (D : D7) (i : Fin 2) : D.host.g i ≠ D.host.q := by
  intro e
  have hc := D.ntypes.g_cond i
  have hq := D.host.hyp.1
  have h1 : D.host.g i % D.host.q = 1 % D.host.q := by
    rw [← Nat.mod_mod_of_dvd _ (show D.host.q ∣ D.host.QS * D.host.q * D.host.d from
      ⟨D.host.QS * D.host.d, by ring⟩), hc]
  rw [e, Nat.mod_self, Nat.mod_eq_of_lt hq.one_lt] at h1
  exact zero_ne_one h1
end GlobalTheory.ShortOwnCompare
