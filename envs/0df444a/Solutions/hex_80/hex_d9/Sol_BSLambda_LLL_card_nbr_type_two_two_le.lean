-- Prove2me | solution 1 for BSLambda.LLL.card_nbr_type_two_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:31:27.917731+00:00
-- url     : https://prove2.me/submissions/aaa00720-8d99-4429-b277-dab4b796e01e

module
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
public import Definitions.hex_99.hex_65.Def_LeanPool_BlockSpectralSensitivity_Numerics_LLLBounds
public import Definitions.hex_1d.hex_7c.Def_LeanPool_BlockSpectralSensitivity_LLL_GateExists
public import Theorems.hex_c6.hex_35.Thm_BSLambda_LLL_exists_inr_of_badTy_eq_true
public import Theorems.hex_6f.hex_b6.Thm_BSLambda_LLL_badVerts_mem_filter_of_mem_nbr
public import Theorems.hex_78.hex_2a.Thm_BSLambda_LLL_badVerts_injOn_type_two
public import Theorems.hex_b0.hex_5b.Thm_BSLambda_Construction_card_block
public import Theorems.hex_07.hex_03.Thm_BSLambda_Construction_gateCoord_fst
public import Theorems.hex_76.hex_2f.Thm_BSLambda_Construction_ind_eq_false_iff
public import Theorems.hex_59.hex_76.Thm_BSLambda_Construction_ind_eq_true_iff
public import Theorems.hex_15.hex_62.Thm_BSLambda_Construction_mem_block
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



set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
open Numerics Construction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ} {Arc : ι → ι → Bool}
namespace BSLambda.LLL
theorem _root_.solution (S : {S : Finset ι // S.card = 9}) :
    ((nbr (badSupp (Arc := Arc)) (Sum.inr S)).filter fun j => badTy j = true).card
      ≤ (Finset.univ.filter fun T : Finset ι =>
          T.card = 9 ∧ 2 ≤ (S.1 ∩ T).card).card - 1 := by
  set N := (nbr (badSupp (Arc := Arc)) (Sum.inr S)).filter fun j ↦ badTy j = true
  -- the support of `S` itself lies in the target but not in the image of the neighbours
  have hSmem : S.1 ∈ Finset.univ.filter fun T : Finset ι ↦ T.card = 9 ∧ 2 ≤ (S.1 ∩ T).card :=
    (Finset.mem_filter_univ _).mpr ⟨S.2, by simp [Finset.inter_self, S.2]⟩
  have hSnot : S.1 ∉ N.image badVerts := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, hjeq⟩
    obtain ⟨T, rfl⟩ := exists_inr_of_badTy_eq_true (Finset.mem_filter.mp hj).2
    exact (mem_nbr.mp (Finset.mem_filter.mp hj).1).1 (congrArg Sum.inr (Subtype.ext hjeq))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.image_subset_iff.mpr fun _ hj ↦ badVerts_mem_filter_of_mem_nbr hj,
      fun h ↦ hSnot (h ▸ hSmem)⟩)
  change (N.image badVerts).card < _ at hlt
  rw [Finset.card_image_of_injOn (badVerts_injOn_type_two (Arc := Arc) (Sum.inr S))] at hlt
  exact Nat.le_sub_one_of_lt hlt
end BSLambda.LLL
