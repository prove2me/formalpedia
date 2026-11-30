-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.hAt_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:51.050469+00:00
-- url     : https://prove2.me/submissions/c63a506a-1ff0-434d-9fa4-5375afb4c8e3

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
import Theorems.hex_2f.hex_8c.Thm_GlobalTheory_RowLaw_GoodPair_ordGe_scale
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_a2.hex_73.Thm_GlobalTheory_RowLaw_GoodPair_ord_of_lg
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_f0.hex_dc.Thm_GlobalTheory_RowLaw_CvEnd_h_ord
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_RowLaw_CvEnd_hasSubst_pair
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_mul
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_subst
import Theorems.hex_4e.hex_61.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_zero
import Theorems.hex_5c.hex_28.Thm_GlobalTheory_RowLaw_CvEnd_taylor
import Theorems.hex_31.hex_4c.Thm_GlobalTheory_RowLaw_CvEnd_weight_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
theorem _root_.solution (H : RLaw X V) {τ : Type} {w : τ → ℕ} {m : ℕ} {a b : κ → MvPowerSeries τ C}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hw : ∀ i, subst b (X.lg i) ∈ ordGe C w m) :
    hAt X a b - ∑ j, subst b (X.lg j) * subst a (dz j X.h) ∈ ordGe C w (2 * m) := by
  have hw' := ord_of_lg H hb hw
  have hB := hasSubst_of_constantCoeff_zero hb
  have h1 : ∀ i, subst b (X.lg i) - b i ∈ ordGe C w (2 * m) := fun i => by
    have h : X.lg i - MvPowerSeries.X i ∈ ordGe C (fun _ : κ => 1) 2 := by
      intro e he
      rw [weight_one] at he
      rw [map_sub, H.lin i e (by omega), sub_self]
    have := ordGe_subst hB (fun j => by rw [one_mul]; exact hw' j) (ordGe_scale (m := m) h)
    rwa [subst_sub hB, subst_X hB] at this
  have hP := hasSubst_pair ha hb
  have h2 : hAt X a b - ∑ j, b j * subst a (dz j X.h) ∈ ordGe C w (2 * m) := by
    have := ordGe_subst (w := w) hP (fun p => by
      obtain ⟨g, x⟩ := p
      fin_cases g
      · simpa [wz] using ordGe_zero _
      · simpa [wz] using hw' x) (ordGe_scale (m := m) (taylor (h_ord H)))
    rw [subst_sub hP, ← coe_substAlgHom hP, map_sum] at this
    convert this using 2
    · rw [coe_substAlgHom hP]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, coe_substAlgHom hP, subst_X hP, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hP]
      congr 1
      congr 1
      funext x
      rw [Function.comp_apply, subst_X hP]
      rfl
  have h3 : ∑ j, (subst b (X.lg j) - b j) * subst a (dz j X.h) ∈ ordGe C w (2 * m) :=
    Submodule.sum_mem _ fun j _ => ordGe_mul (h1 j) (ordGe_zero _)
  have h4 := Submodule.sub_mem _ h2 h3
  simp only [sub_mul, Finset.sum_sub_distrib] at h4
  convert h4 using 1
  ring
end GlobalTheory.RowLaw.GoodPair
