-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.const_dF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:48.770328+00:00
-- url     : https://prove2.me/submissions/6c66a1a7-a942-4d2e-b5a6-46e7330ca135

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_43.hex_16.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_zero_first
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (G : FGLaw C dd) (i j : Fin dd) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F i)) = if j = i then 1 else 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C ((0 : Fin 1), j) f)) (G.unit i)
  simp only [pderiv_eval_pair constant_zero_zero_first] at h
  have e0 : ∀ r, MvPowerSeries.pderiv C ((0 : Fin 1), j) ((![0, pt C dd 0] : Fin 2 → Pt C 1 dd) 0 r) = 0 :=
    fun r => by simp
  have e1 : ∀ r, MvPowerSeries.pderiv C ((0 : Fin 1), j) ((![0, pt C dd 0] : Fin 2 → Pt C 1 dd) 1 r) =
      if r = j then 1 else 0 := fun r => by
    show MvPowerSeries.pderiv C ((0 : Fin 1), j) (MvPowerSeries.X ((0 : Fin 1), r)) = _
    split_ifs with hr
    · subst hr
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne (fun h' => hr (Prod.ext_iff.1 h').2)
  simp only [e0, e1, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, constantCoeff_ev constant_zero_zero_first] at h
  rw [h]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [if_neg hji, MvPowerSeries.pderiv_X_of_ne (fun h' => hji (Prod.ext_iff.1 h').2.symm), map_zero]
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
