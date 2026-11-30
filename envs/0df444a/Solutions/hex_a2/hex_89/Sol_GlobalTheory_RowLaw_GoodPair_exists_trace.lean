-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.exists_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:53.886738+00:00
-- url     : https://prove2.me/submissions/2a0279d8-d4d4-4635-a344-ceff1f84b8f2

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_65.hex_48.Thm_GlobalTheory_RowLaw_GoodPair_sc_const
import Theorems.hex_ca.hex_b8.Thm_GlobalTheory_RowLaw_GoodPair_sc_int
import Theorems.hex_ed.hex_d7.Thm_GlobalTheory_RowLaw_GoodPair_subst_hAt
import Theorems.hex_1f.hex_e2.Thm_GlobalTheory_RowLaw_GoodPair_hAt_sym
import Theorems.hex_15.hex_21.Thm_GlobalTheory_RowLaw_GoodPair_exists_sum
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_b5.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_add_mem
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_RowLaw_AddCurve_intS_subst
import Theorems.hex_ba.hex_46.Thm_GlobalTheory_RowLaw_CvEnd_intS_subst
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_RowLaw_CvGroup_add_mem
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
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


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution [CharZero C] (H : RLaw X V) {ζ : C} (hζ : V.Ge 0 ζ) (k : Fin 2) (n : ℕ)
    {a b : κ → MvPowerSeries (Fin 2) C}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hai : ∀ i, IntS V (a i)) (hbi : ∀ i, IntS V (b i)) (hbk : ∀ z i, rescale (sc k z) (b i) = b i) :
    ∃ S : κ → MvPowerSeries (Fin 2) C, (∀ i, constantCoeff (S i) = 0) ∧
      (∀ i, subst S (X.lg i) = ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (subst a (X.lg i))) ∧
      ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (hAt X a b) - hAt X b S ∈ logInt V (Fin 2) ∧
      ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (hAt X b a) - hAt X b S ∈ logInt V (Fin 2) := by
  have ha' : ∀ j i, constantCoeff (rescale (sc k (ζ ^ j)) (a i)) = 0 := fun j i => by
    rw [rescale_eq_subst]; exact constantCoeff_subst_zero (sc_const _) (ha i)
  have hai' : ∀ j i, IntS V (rescale (sc k (ζ ^ j)) (a i)) := fun j i => by
    rw [rescale_eq_subst]; exact GlobalTheory.RowVal.intS_subst (sc_const _) (sc_int k (hζ.pow j)) (hai i)
  obtain ⟨S, h0, hi, hl, hh⟩ := exists_sum H (a := fun j i => rescale (sc k (ζ ^ j)) (a i)) ha' hb hai' hbi n
  have e1 : ∀ j, rescale (sc k (ζ ^ j)) (hAt X a b) = hAt X (fun i => rescale (sc k (ζ ^ j)) (a i)) b := fun j => by
    rw [rescale_eq_subst, subst_hAt X ha hb (sc_const _)]
    simp only [← rescale_eq_subst, hbk]
  have e2 : ∀ j, rescale (sc k (ζ ^ j)) (hAt X b a) = hAt X b (fun i => rescale (sc k (ζ ^ j)) (a i)) := fun j => by
    rw [rescale_eq_subst, subst_hAt X hb ha (sc_const _)]
    simp only [← rescale_eq_subst, hbk]
  have k1 : ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (hAt X a b) - hAt X b S ∈ logInt V (Fin 2) := by
    have := add_mem hh (hAt_sym H hb h0 hbi hi)
    simp only [e1]
    convert this using 1
    ring
  refine ⟨S, h0, fun i => ?_, k1, ?_⟩
  · rw [hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rescale_eq_subst]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (hasSubst_of_constantCoeff_zero (sc_const _))]
  · have := add_mem k1 (sum_mem fun j (_ : j ∈ Finset.range n) => hAt_sym H (ha' j) hb (hai' j) hbi)
    simp only [e1, Finset.sum_sub_distrib] at this
    simp only [e2]
    convert this using 1
    ring
end GlobalTheory.RowLaw.GoodPair
