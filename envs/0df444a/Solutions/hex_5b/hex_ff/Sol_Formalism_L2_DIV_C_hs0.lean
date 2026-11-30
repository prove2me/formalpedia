-- Prove2me | solution 1 for Formalism.L2.DIV.C.hs0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:58.099187+00:00
-- url     : https://prove2.me/submissions/b4d537b4-277f-4a75-88ac-0dee51e1f1e4

import Definitions.hex_d3.hex_92.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
import Definitions.hex_e7.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TwoPlaces
import Definitions.hex_93.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_SerAlongComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.C
open Formalism.DworkPowerSeriesWeights (Integral mvExp serAlong)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open MvPowerSeries
open Formalism.L2.Th1.D.BiextensionAlongSeries Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
variable {K : Type} [Field K]
namespace Formalism.L2.DIV.C
theorem _root_.solution {α β : Type} [Finite α] {u : α → MvPowerSeries β K} (h : ∀ a, constantCoeff (u a) = 0) : HasSubst u :=
  hasSubst_of_constantCoeff_zero h
end Formalism.L2.DIV.C
