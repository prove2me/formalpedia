-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.JF_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:58:49.434943+00:00
-- url     : https://prove2.me/submissions/bda3b0e7-27dd-439d-a9f3-641e0d1ed5a6

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (k i : Fin dd) :
    IntS V (JF Y.B.G k i) := by
  refine intS_ev constant_zero_first_then_zero (fun k' j => ?_) (intS_pderiv (Y.intF k) _)
  fin_cases k'
  · exact intS_X _
  · exact intS_zero
end Formalism.L2.FormalSeriesBounds.MulLFrob
