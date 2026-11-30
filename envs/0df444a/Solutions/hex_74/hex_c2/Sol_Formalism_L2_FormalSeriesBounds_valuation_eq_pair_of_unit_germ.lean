-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_unit_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:05.055203+00:00
-- url     : https://prove2.me/submissions/15ee87a1-c13b-4173-a2a4-1d0ce8430c1d

import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Theorems.hex_7f.hex_09.Thm_Formalism_L2_FormalSeriesBounds_logCoord_holds
import Theorems.hex_1e.hex_d4.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_log_unit_germ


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
    (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V) (Ls : LetSys C dd) (n : ℕ)
    (h2 : UnitSt Y p) (h3 : GermLiftSt Y p H) : ValEqPSt Y p H Ls n :=
  valuation_eq_pair_of_log_unit_germ Y p H Ls n (logCoord_holds Y p) h2 h3
end Formalism.L2.FormalSeriesBounds
