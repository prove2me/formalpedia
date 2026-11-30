-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.eval_multiplication_pair_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:21:55.174058+00:00
-- url     : https://prove2.me/submissions/df7150d4-6f8d-4230-b649-cfee51e2d023

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Theorems.hex_75.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_constant_zero_multiplication_pair
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
import Theorems.hex_9e.hex_68.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_eval_identity_point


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
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
theorem _root_.solution (Y : FBChart C V O dd) (g : PS C 2 dd) :
    ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (ev (n := 2) ![M2 Y, pt C dd 1] g) =
      ev (n := 1) ![mulL Y.B.G.F V.l, 0] g := by
  rw [ev_ev (constant_zero_multiplication_pair Y) ZeroPointGroupLaw.constant_zero_first_then_zero]
  congr 1
  funext k i
  fin_cases k
  · show ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (ev (n := 2) ![pt C dd 0] (mulL Y.B.G.F V.l i)) =
      mulL Y.B.G.F V.l i
    rw [ev_ev (z0_1 _ (z0_pt 0)) ZeroPointGroupLaw.constant_zero_first_then_zero]
    have e : (fun k' i' => ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd)
        ((![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) k' i')) = ![pt C dd 0] := by
      funext k' i'
      fin_cases k'
      exact ev_X ZeroPointGroupLaw.constant_zero_first_then_zero 0 i'
    rw [e, ZeroPointGroupLaw.eval_identity_point]
  · exact ev_X ZeroPointGroupLaw.constant_zero_first_then_zero 1 i
end Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
