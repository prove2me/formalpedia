-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.hph2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:58:07.215078+00:00
-- url     : https://prove2.me/submissions/3997adf8-8713-49ed-8ebb-63b6eb13d263

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) : Y.B.ph2 = ex (ev (n := 3) ![p3 0, p3 1] Y.h + ev (n := 3) ![p3 0, p3 2] Y.h -
    ev (n := 3) ![p3 0, SS Y.B.G] Y.h) := by
  have := Y.gauge.ph2
  rwa [toK_self, FK_self] at this
end Formalism.L2.FormalSeriesBounds.FunEq
