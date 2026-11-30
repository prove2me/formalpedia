-- Prove2me | solution 1 for BSLambda.LLL.card_typeA_through_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:33:18.362783+00:00
-- url     : https://prove2.me/submissions/9f033382-20ff-4d5e-b70f-08cfcb37652e

module
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
public import Definitions.hex_99.hex_65.Def_LeanPool_BlockSpectralSensitivity_Numerics_LLLBounds
public import Definitions.hex_1d.hex_7c.Def_LeanPool_BlockSpectralSensitivity_LLL_GateExists
public import Theorems.hex_41.hex_09.Thm_BSLambda_LLL_headOut_none
public import Theorems.hex_31.hex_66.Thm_BSLambda_LLL_headOut_some
public import Theorems.hex_e8.hex_52.Thm_BSLambda_LLL_card_typeA_owner_bot
public import Theorems.hex_10.hex_20.Thm_BSLambda_LLL_card_typeA_bot_bot
public import Theorems.hex_b0.hex_5b.Thm_BSLambda_Construction_card_block
public import Theorems.hex_07.hex_03.Thm_BSLambda_Construction_gateCoord_fst
public import Theorems.hex_76.hex_2f.Thm_BSLambda_Construction_ind_eq_false_iff
public import Theorems.hex_59.hex_76.Thm_BSLambda_Construction_ind_eq_true_iff
public import Theorems.hex_15.hex_62.Thm_BSLambda_Construction_mem_block
public import Theorems.hex_dc.hex_30.Thm_BSLambda_IsTournament_arc_asymm
public import Theorems.hex_4d.hex_ed.Thm_BSLambda_LLL_Flag1_Active_arc_owner_bot
public import Theorems.hex_b7.hex_f0.Thm_BSLambda_LLL_Flag1_mem_nonOwners
public import Theorems.hex_a3.hex_a7.Thm_BSLambda_LLL_Flag1_mem_supp
public import Theorems.hex_e1.hex_ae.Thm_BSLambda_LLL_avoid_empty
public import Theorems.hex_12.hex_5d.Thm_BSLambda_LLL_glue_apply_of_mem
public import Theorems.hex_9a.hex_15.Thm_BSLambda_LLL_glue_apply_of_notMem
public import Theorems.hex_0a.hex_8f.Thm_BSLambda_LLL_mem_arcSet
public import Theorems.hex_c5.hex_e9.Thm_BSLambda_LLL_mem_avoid
public import Theorems.hex_04.hex_78.Thm_BSLambda_LLL_mem_discSet
public import Theorems.hex_11.hex_3f.Thm_BSLambda_LLL_mem_fibre
public import Theorems.hex_38.hex_73.Thm_BSLambda_LLL_mem_missArcs
public import Theorems.hex_5f.hex_32.Thm_BSLambda_LLL_mem_missSet
public import Theorems.hex_a6.hex_a5.Thm_BSLambda_LLL_mem_nbr
public import Theorems.hex_bc.hex_35.Thm_BSLambda_LLL_mem_ownerGates
public import Theorems.hex_3f.hex_72.Thm_BSLambda_LLL_mem_zeroSet
public import Theorems.hex_43.hex_58.Thm_BSLambda_LLL_pr_empty
public import Theorems.hex_67.hex_e4.Thm_BSLambda_LLL_pr_univ
public import Theorems.hex_cc.hex_50.Thm_BSLambda_Numerics_typeAFlagSum_eq
public import Theorems.hex_f8.hex_11.Thm_BSLambda_PartialAssign_dist_eq_zero_iff
public import Theorems.hex_67.hex_af.Thm_BSLambda_PartialAssign_indUnion_eq_false_iff
public import Theorems.hex_0a.hex_ee.Thm_BSLambda_PartialAssign_indUnion_eq_true_iff
public import Theorems.hex_f4.hex_12.Thm_BSLambda_PartialAssign_mem_cube
public import Theorems.hex_64.hex_90.Thm_BSLambda_PartialAssign_mem_fixedSet
public import Theorems.hex_1d.hex_9f.Thm_BSLambda_PartialAssign_mem_violSet
public import Theorems.hex_de.hex_f1.Thm_BSLambda_PartialAssign_proj_apply
public import Theorems.hex_bf.hex_ad.Thm_BSLambda_PartialAssign_proj_sat
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_c7.hex_14.Thm_BSLambda_mem_commonIn
public import Theorems.hex_9e.hex_94.Thm_BSLambda_mem_commonOut
public import Theorems.hex_a5.hex_ae.Thm_BSLambda_mem_inNbrs
public import Theorems.hex_87.hex_15.Thm_BSLambda_mem_middles
public import Theorems.hex_bc.hex_91.Thm_BSLambda_mem_outNbrs
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.Construction.card_block
attribute [local simp] BSLambda.Construction.gateCoord_fst
attribute [local simp] BSLambda.Construction.ind_eq_false_iff
attribute [local simp] BSLambda.Construction.ind_eq_true_iff
attribute [local simp] BSLambda.Construction.mem_block
attribute [local simp] BSLambda.LLL.Flag1.mem_nonOwners
attribute [local simp] BSLambda.LLL.Flag1.mem_supp
attribute [local simp] BSLambda.LLL.avoid_empty
attribute [local simp] BSLambda.LLL.glue_apply_of_mem
attribute [local simp] BSLambda.LLL.glue_apply_of_notMem
attribute [local simp] BSLambda.LLL.mem_arcSet
attribute [local simp] BSLambda.LLL.mem_avoid
attribute [local simp] BSLambda.LLL.mem_discSet
attribute [local simp] BSLambda.LLL.mem_fibre
attribute [local simp] BSLambda.LLL.mem_missArcs
attribute [local simp] BSLambda.LLL.mem_missSet
attribute [local simp] BSLambda.LLL.mem_nbr
attribute [local simp] BSLambda.LLL.mem_ownerGates
attribute [local simp] BSLambda.LLL.mem_zeroSet
attribute [local simp] BSLambda.LLL.pr_empty
attribute [local simp] BSLambda.LLL.pr_univ
attribute [local simp] BSLambda.PartialAssign.dist_eq_zero_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_false_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_true_iff
attribute [local simp] BSLambda.PartialAssign.mem_cube
attribute [local simp] BSLambda.PartialAssign.mem_fixedSet
attribute [local simp] BSLambda.PartialAssign.mem_violSet
attribute [local simp] BSLambda.PartialAssign.proj_apply
attribute [local simp] BSLambda.PartialAssign.proj_sat
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.mem_commonIn
attribute [local simp] BSLambda.mem_commonOut
attribute [local simp] BSLambda.mem_inNbrs
attribute [local simp] BSLambda.mem_middles
attribute [local simp] BSLambda.mem_outNbrs
attribute [local simp] BSLambda.zeroInput_apply


attribute [local simp] BSLambda.LLL.headOut_none
attribute [local simp] BSLambda.LLL.headOut_some

set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
open Numerics Construction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ} {Arc : ι → ι → Bool}
open scoped Classical
namespace BSLambda.LLL
theorem _root_.solution (hT : IsDRTournamentWith Arc 7005 3502)
    {u v : ι} (huv : u ≠ v) (harc : Arc u v = true) :
    (Finset.univ.filter fun G : Flag1 ι =>
        G.Active Arc ∧ G.top = none ∧ u ∈ G.supp ∧ v ∈ G.supp).card
      ≤ 143100492510 := by
  have hrev : Arc v u ≠ true := hT.arc_asymm harc
  have hsub : (Finset.univ.filter fun G : Flag1 ι ↦
        G.Active Arc ∧ G.top = none ∧ u ∈ G.supp ∧ v ∈ G.supp) ⊆
      (Finset.univ.filter fun G : Flag1 ι ↦
        G.Active Arc ∧ G.top = none ∧ G.owner = u ∧ v ∈ G.bot) ∪
      (Finset.univ.filter fun G : Flag1 ι ↦
        G.Active Arc ∧ G.top = none ∧ u ∈ G.bot ∧ v ∈ G.bot) := by
    intro G hG
    obtain ⟨hAct, ha, hu, hv⟩ := (Finset.mem_filter_univ _).mp hG
    simp only [Flag1.mem_supp, Flag1.mem_nonOwners, ha, Option.not_mem_none, false_or]
      at hu hv
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact Or.inl ⟨hAct, ha, rfl, hv⟩
    · rcases hv with rfl | hv
      · exact absurd (hAct.arc_owner_bot hu) hrev
      · exact Or.inr ⟨hAct, ha, hu, hv⟩
  have howner := card_typeA_owner_bot hT (u := u) (v := v)
  have hbottom := card_typeA_bot_bot hT huv
  simp only [Nat.reduceSub] at howner hbottom
  exact (Finset.card_le_card hsub).trans (((Finset.card_union_le _ _).trans
    (add_le_add howner hbottom)).trans
    (le_of_eq typeAFlagSum_eq))
end BSLambda.LLL
