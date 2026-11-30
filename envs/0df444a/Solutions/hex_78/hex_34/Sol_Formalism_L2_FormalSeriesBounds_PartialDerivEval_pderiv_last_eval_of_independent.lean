-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_of_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:15.991162+00:00
-- url     : https://prove2.me/submissions/8a3160d2-8869-409c-bd02-b4d98c8e9eba

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_e5.hex_be.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_killE
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
private theorem p2mCheckedPointCoeff {n : ℕ} (k : Fin n) (i : Fin dd) : constantCoeff (pt C dd k i) = 0 := constantCoeff_X _
private theorem p2mCheckedThirdPoint (A : Pt C 3 dd) (hA0 : ∀ j, constantCoeff (A j) = 0) : Z0 (![A, pt C dd 2] : Fin 2 → Pt C 3 dd) := by
  intro k i; fin_cases k
  · exact hA0 i
  · exact p2mCheckedPointCoeff _ _
#print axioms p2mCheckedPointCoeff
#print axioms p2mCheckedThirdPoint
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution (A : Pt C 3 dd) (hA0 : ∀ j, constantCoeff (A j) = 0) (i : Fin dd)
    (hA : ∀ j, pderiv C ((2 : Fin 3), i) (A j) = 0) (f : PS C 2 dd) :
    pderiv C ((2 : Fin 3), i) (ev (n := 3) ![A, pt C dd 2] f) = ev (n := 3) ![A, pt C dd 2] (pderiv C ((1 : Fin 2), i) f) := by
  rw [pderiv_eval_pair (_root_.Formalism.L2.FormalSeriesBounds.PartialDerivEval.p2mCheckedThirdPoint A hA0)]
  have e1 : ∑ j, ev (n := 3) ![A, pt C dd 2] (pderiv C ((0 : Fin 2), j) f) *
      pderiv C ((2 : Fin 3), i) ((![A, pt C dd 2] : Fin 2 → Pt C 3 dd) 0 j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show ((![A, pt C dd 2] : Fin 2 → Pt C 3 dd) 0 j) = A j from rfl, hA j, mul_zero]
  rw [e1, zero_add, Finset.sum_eq_single i]
  · rw [show ((![A, pt C dd 2] : Fin 2 → Pt C 3 dd) 1 i) = X ((2 : Fin 3), i) from rfl, pderiv_X_self, mul_one]
  · intro j _ hj
    rw [show ((![A, pt C dd 2] : Fin 2 → Pt C 3 dd) 1 j) = X ((2 : Fin 3), j) from rfl,
      pderiv_X_of_ne (fun h => hj (Prod.mk.inj h).2), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
