-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.powerSeries_const_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:55.259588+00:00
-- url     : https://prove2.me/submissions/31622586-d466-4ed4-8d51-98f8c805504c

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution (K : Type) [Field K] (a : K) (ha : a ≠ 0) :
    ∃ u : (PowerSeries K)ˣ, algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) u =
      ((algebraMap (PowerSeries K) (FractionRing (PowerSeries K))).comp PowerSeries.C) a :=
  ⟨Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom (Units.mk0 a ha), rfl⟩
end GlobalTheory.TrivialValuationTest
