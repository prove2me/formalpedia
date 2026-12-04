-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.int_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:51.245727+00:00
-- url     : https://prove2.me/submissions/a26e8403-3a0f-4a74-9984-3ef5f0e6f563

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
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_C
import Theorems.hex_5c.hex_08.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_add
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_sub
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_tder_of_exp
import Theorems.hex_72.hex_f2.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_zero
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_RowLaw_GaugeDeriv_tr_prop
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_gp
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_hAt
import Theorems.hex_ef.hex_34.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_addP
import Theorems.hex_de.hex_78.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_addP
import Theorems.hex_95.hex_cc.Thm_GlobalTheory_RowLaw_GaugeDeriv_hAt_zero_right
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
theorem _root_.solution : IntS V (subst (addP Y a b) (Y.sg v) - subst a (Y.sg v) - subst b (Y.sg v)) := by
  haveI := R.charZero
  have hp := tr_prop (P := fun f => constantCoeff f = 0) ha hb (c := fun _ => 0) fun _ => map_zero _
  have hs := hasSubst_of_constantCoeff_zero hp
  have hA := cc_addP R (cc_gp (C := C) (κ := κ) (0 : Fin 3)) (cc_gp 1)
  have e1 : (fun i => subst (tr a b fun _ => 0) (addP Y (gp C κ (0 : Fin 3)) (gp C κ 1) i)) = addP Y a b := by
    funext i
    rw [subst_addP R (cc_gp 0) (cc_gp 1) hp, subst_gp hp, subst_gp hp]
    rfl
  have h := int_tder_of_exp hp (tr (fun _ => 0) (fun _ => 0) fun i => MvPowerSeries.C (v i))
    (tr_prop hai hbi fun _ => int_zero) (tr_prop (fun _ => int_zero) (fun _ => int_zero) fun i => int_C (hv i))
    (by rw [map_sub, map_add, cc_hAt R (cc_gp _) (cc_gp _), cc_hAt R (cc_gp _) (cc_gp _), cc_hAt R hA (cc_gp _)]; simp)
    R.ph1 (by
      rw [subst_sub hs, subst_add hs, subst_hAt (cc_gp _) (cc_gp _) hp, subst_hAt (cc_gp _) (cc_gp _) hp,
        subst_hAt hA (cc_gp _) hp, e1]
      simp only [subst_gp hp]
      show hAt Y a (fun _ => 0) + hAt Y b (fun _ => 0) - hAt Y (addP Y a b) (fun _ => 0) = 0
      rw [hAt_zero_right R ha, hAt_zero_right R hb, hAt_zero_right R (cc_addP R ha hb)]
      simp)
  have e2 : (fun i => tder (tr a b fun _ => 0) (tr (fun _ => 0) (fun _ => 0) fun i => MvPowerSeries.C (v i))
      (addP Y (gp C κ (0 : Fin 3)) (gp C κ 1) i)) = fun _ => 0 := by
    funext i
    rw [tder_addP R (cc_gp 0) (cc_gp 1) hp]
    simp only [tder_gp hp]
    refine tder_zero _ (fun x => ?_) _
    show tder _ (fun _ => 0) _ + tder _ (fun _ => 0) _ = 0
    rw [tder_zero _ (fun _ => rfl), tder_zero _ (fun _ => rfl), add_zero]
  rw [tder_sub hp, tder_add hp, tder_hAt (cc_gp _) (cc_gp _) hp, tder_hAt (cc_gp _) (cc_gp _) hp,
    tder_hAt hA (cc_gp _) hp, e1, e2] at h
  simp only [subst_gp hp, tder_gp hp] at h
  change IntS V (tder (pr a fun _ => 0) (pr (fun _ => 0) fun i => MvPowerSeries.C (v i)) Y.h +
    tder (pr b fun _ => 0) (pr (fun _ => 0) fun i => MvPowerSeries.C (v i)) Y.h -
    tder (pr (addP Y a b) fun _ => 0) (pr (fun _ => 0) fun i => MvPowerSeries.C (v i)) Y.h) at h
  rw [tder_sg ha, tder_sg hb, tder_sg (cc_addP R ha hb)] at h
  convert h using 1
  ring
end GlobalTheory.RowLaw.GaugeDeriv
