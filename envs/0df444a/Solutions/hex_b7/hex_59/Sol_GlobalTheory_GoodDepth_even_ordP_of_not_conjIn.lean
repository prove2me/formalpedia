-- Prove2me | solution 1 for GlobalTheory.GoodDepth.even_ordP_of_not_conjIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:51:42.567039+00:00
-- url     : https://prove2.me/submissions/a3492ff9-57fd-4806-86d1-cb548e2e4ce6

import Mathlib
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodDepth
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
namespace GlobalTheory.GoodDepth
theorem _root_.solution {N : NumDatum} {l : ℕ} (hI : Inert N l) (hC : ¬ ConjIn N l) : Even (N.ordP l) := by
  unfold NumDatum.ordP
  by_cases hc : N.cls l = PrimeClass.signal
  · rw [if_pos hc]; exact even_two_mul _
  · rw [if_neg hc]
    exact Nat.not_odd_iff_even.1 fun h => hC ⟨hI.resolve_right hc, h⟩
end GlobalTheory.GoodDepth
