-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.snd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:07.761131+00:00
-- url     : https://prove2.me/submissions/6901d13e-b3c8-48ae-8467-39f7cd99dde2

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
open PartialDerivEval FirstUnitSeriesIntegrality MulLFrob LiftedCoordinateEvaluation MvPowerSeries
variable {C : Type} [Field C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
theorem _root_.solution (ν : Fin 1 × Fin dd →₀ ℕ) :
    (ν.mapDomain Prod.snd).mapDomain (fun x : Fin dd => ((0 : Fin 1), x)) = ν := by
  rw [← Finsupp.mapDomain_comp]
  have e : ((fun x : Fin dd => ((0 : Fin 1), x)) ∘ Prod.snd) = id := by
    funext p
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [e, Finsupp.mapDomain_id]
end Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
