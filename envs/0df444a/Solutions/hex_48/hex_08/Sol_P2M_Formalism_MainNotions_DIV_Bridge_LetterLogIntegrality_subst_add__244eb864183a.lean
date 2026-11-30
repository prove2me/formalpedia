-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_add__244eb864183a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:00.782872+00:00
-- url     : https://prove2.me/submissions/d3fddc64-be60-41da-ae8e-b7a1a9f55e8a

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable {σ τ K : Type} [Field K]
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution {b : σ → MvPowerSeries τ K} (hb : MvPowerSeries.HasSubst b) (f g : MvPowerSeries σ K) :
    MvPowerSeries.subst b (f + g) = MvPowerSeries.subst b f + MvPowerSeries.subst b g := by
  rw [← MvPowerSeries.coe_substAlgHom hb, map_add]
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
