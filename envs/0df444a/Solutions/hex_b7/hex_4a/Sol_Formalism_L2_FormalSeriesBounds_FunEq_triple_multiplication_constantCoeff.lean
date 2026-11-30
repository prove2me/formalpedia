-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_constantCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:06:57.798926+00:00
-- url     : https://prove2.me/submissions/48d2edc5-1bbe-43a1-bfc6-91392595445e

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
theorem _root_.solution (G : FGLaw C dd) (n : ℕ) (k : Fin dd) : constantCoeff (m3 G n k) = 0 :=
  const_ev (z0_1 _ (z0p3 0)) (multiplication_constantCoeff_zero G n k)
end Formalism.L2.FormalSeriesBounds.FunEq
