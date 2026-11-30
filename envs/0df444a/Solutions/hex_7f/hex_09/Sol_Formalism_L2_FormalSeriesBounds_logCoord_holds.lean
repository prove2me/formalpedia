-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.logCoord_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:17.702449+00:00
-- url     : https://prove2.me/submissions/ee8b8e96-f4e6-47c4-bbc9-e0c78326c4a8

import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Theorems.hex_c8.hex_61.Thm_Formalism_L2_FormalSeriesBounds_expODE
import Theorems.hex_ac.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_logCoord_of_ode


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
    (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) : LogCoordSt Y p :=
  logCoord_of_ode p (expODE Y)
end Formalism.L2.FormalSeriesBounds
