-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.int_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:54:20.876389+00:00
-- url     : https://prove2.me/submissions/7d966437-7e88-4f09-bc3e-3a9750a4df7a

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_1e.hex_9a.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_zero
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_neg
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_C
import Theorems.hex_5c.hex_08.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_add
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_sub
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_tder_of_exp
import Theorems.hex_72.hex_f2.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_zero
import Theorems.hex_3c.hex_39.Thm_GlobalTheory_RowLaw_GaugeDeriv_pr_prop
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_RowLaw_GaugeDeriv_tr_prop
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_gp
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_hAt
import Theorems.hex_ef.hex_34.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_addP
import Theorems.hex_de.hex_78.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_addP
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_RowLaw_GaugeDeriv_lg_zero
import Theorems.hex_b1.hex_5a.Thm_GlobalTheory_RowLaw_GaugeDeriv_addP_zero
import Theorems.hex_95.hex_cc.Thm_GlobalTheory_RowLaw_GaugeDeriv_hAt_zero_right
import Theorems.hex_74.hex_29.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_lg_zero
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_hAt
import Theorems.hex_08.hex_c9.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_hAt
import Theorems.hex_71.hex_13.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_sg
import Theorems.hex_f1.hex_10.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_gp
import Theorems.hex_4b.hex_eb.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_gp
import Theorems.hex_e3.hex_6c.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_addP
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
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
variable (R : RLaw Y V)
include R
variable {a b : κ → MvPowerSeries τ C} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
  (hai : ∀ i, IntS V (a i)) (hbi : ∀ i, IntS V (b i))
include ha hb hai hbi
variable {v : κ → C} (hv : ∀ i, V.Ge 0 (v i))
include hv
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution : IntS V (subst a (Y.sg v) + tder (pr a b) (pr (fun _ => 0) (invF Y v b)) Y.h) := by
  haveI := R.charZero
  have hp := tr_prop (P := fun f => constantCoeff f = 0) ha hb (c := fun _ => 0) fun _ => map_zero _
  have hs := hasSubst_of_constantCoeff_zero hp
  have hA := cc_addP R (cc_gp (C := C) (κ := κ) (1 : Fin 3)) (cc_gp 2)
  have e1 : (fun i => subst (tr a b fun _ => 0) (addP Y (gp C κ (1 : Fin 3)) (gp C κ 2) i)) = b := by
    funext i
    rw [subst_addP R (cc_gp 1) (cc_gp 2) hp, subst_gp hp, subst_gp hp]
    exact congrFun (addP_zero R hb) i
  have h := int_tder_of_exp hp (tr (fun _ => 0) (fun _ => 0) fun i => MvPowerSeries.C (v i))
    (tr_prop hai hbi fun _ => int_zero) (tr_prop (fun _ => int_zero) (fun _ => int_zero) fun i => int_C (hv i))
    (by rw [map_sub, map_add, cc_hAt R (cc_gp _) (cc_gp _), cc_hAt R (cc_gp _) (cc_gp _), cc_hAt R (cc_gp _) hA]; simp)
    R.ph2 (by
      rw [subst_sub hs, subst_add hs, subst_hAt (cc_gp _) (cc_gp _) hp, subst_hAt (cc_gp _) (cc_gp _) hp,
        subst_hAt (cc_gp _) hA hp, e1]
      simp only [subst_gp hp]
      show hAt Y a b + hAt Y a (fun _ => 0) - hAt Y a b = 0
      rw [hAt_zero_right R ha]
      simp)
  have e2 : (fun i => tder (tr a b fun _ => 0) (tr (fun _ => 0) (fun _ => 0) fun i => MvPowerSeries.C (v i))
      (addP Y (gp C κ (1 : Fin 3)) (gp C κ 2) i)) = invF Y v b := by
    funext i
    rw [tder_addP R (cc_gp 1) (cc_gp 2) hp]
    simp only [tder_gp hp, subst_gp hp]
    show tder (fun x => subst b (Y.lg x) + subst (fun _ => 0) (Y.lg x))
      (fun x => tder b (fun _ => 0) (Y.lg x) + tder (fun _ => 0) (fun i => MvPowerSeries.C (v i)) (Y.lg x)) (Y.ex i) = _
    simp only [lg_zero R, add_zero, tder_lg_zero R, tder_zero b (fun _ => rfl), zero_add]
    rfl
  rw [tder_sub hp, tder_add hp, tder_hAt (cc_gp _) (cc_gp _) hp, tder_hAt (cc_gp _) (cc_gp _) hp,
    tder_hAt (cc_gp _) hA hp, e1, e2] at h
  simp only [subst_gp hp, tder_gp hp] at h
  change IntS V (tder (pr a b) (pr (fun _ => 0) fun _ => 0) Y.h +
    tder (pr a fun _ => 0) (pr (fun _ => 0) fun i => MvPowerSeries.C (v i)) Y.h -
    tder (pr a b) (pr (fun _ => 0) (invF Y v b)) Y.h) at h
  rw [tder_sg ha, tder_zero _ (pr_prop (P := fun f => f = 0) (fun _ => rfl) fun _ => rfl)] at h
  convert int_neg h using 1
  ring
end GlobalTheory.RowLaw.GaugeDeriv
