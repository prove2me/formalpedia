-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.constant_zero_multiplication_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:32:58.675931+00:00
-- url     : https://prove2.me/submissions/77b7bb21-b3d2-4f03-802b-3d884f644519

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_cc.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_constantCoeff
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) :
    Z0 (![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1] : Fin 3 → Pt C 2 dd) := fun k j => by
  fin_cases k
  · exact double_multiplication_constantCoeff Y.B.G n j
  · exact z0_pt 0 j
  · exact z0_pt 1 j
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
