-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.lam_Rn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:06.260024+00:00
-- url     : https://prove2.me/submissions/bb6f0455-9c56-48d1-9756-33d2e0832510

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Theorems.hex_a1.hex_e4.Thm_Formalism_MainNotions_NormalSetCounting_gT_posTL
import Theorems.hex_5c.hex_3d.Thm_Formalism_MainNotions_NormalSetCounting_tl_surj
import Theorems.hex_99.hex_31.Thm_Formalism_MainNotions_NormalSetCounting_trueLet_vec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_df.hex_44.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_map
import Theorems.hex_4e.hex_a9.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_sDegs_rename
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
section Congr
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}
end Congr
section Geo
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
end Geo
section Fac
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) {K : ℕ} [NeZero K]
private theorem exists_gT_eq_and_posTL_eq_of_not_isW (hV : Fr.Valid L₁ N₁) {nL : ZMod J → ℕ} (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card)
    (j : ZMod J) (x : ℤ) (hx : x ∈ Fr.letters (segZ j)) (hW : ¬ Fr.IsW (segZ j) x) :
    ∃ s, gT Fr nL x = (⟨j, s⟩ : TL J nL r) ∧ posTL Fr (⟨j, s⟩ : TL J nL r) = x := by
  obtain ⟨s, hs⟩ := tl_surj hV hnL j x hx hW
  exact ⟨s, by rw [← hs, gT_posTL hV hnL], hs⟩
end Fac
end Formalism.MainNotions.NormalSetCounting
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) {K : ℕ} [NeZero K]
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (hsgn : ∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val))) (j : ZMod J)
    (A : MvPolynomial (ℤ × Fin K) O)
    (hA : A ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) v.1})
    (S : Set (TL J Dt.nL r)) (Sz : Set ℤ)
    (hS : ∀ s, (⟨j, s⟩ : TL J Dt.nL r) ∈ S ↔ posTL Fr (⟨j, s⟩ : TL J Dt.nL r) ∈ Sz) :
    lam1S Dt.trueLet S (Rn Fr Dt.nL A) ≤ lam1S LZ Sz A := by
  have hinj : Function.Injective (algebraMap O (KK O)) := IsFractionRing.injective O (FractionRing O)
  obtain ⟨A', rfl⟩ : ∃ A' : MvPolynomial ({x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} × Fin K) O,
      rename (fun v : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} × Fin K => (v.1.val, v.2)) A' = A := by
    refine exists_rename_eq_of_vars_subset_range A _ ?_ ?_
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    · intro v hv
      obtain ⟨hx, hW⟩ := (mem_supported.mp hA) hv
      exact ⟨(⟨v.1, hx, hW⟩, v.2), rfl⟩
  have hgood : ∀ i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x},
      ∃ s, gT Fr Dt.nL i.val = (⟨j, s⟩ : TL J Dt.nL r) ∧ posTL Fr (⟨j, s⟩ : TL J Dt.nL r) = i.val :=
    fun i => exists_gT_eq_and_posTL_eq_of_not_isW hV hnL j i.val i.2.1 i.2.2
  have hpos : ∀ i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x},
      posTL Fr (gT Fr Dt.nL i.val) = i.val := by
    intro i
    obtain ⟨s, hs, hs'⟩ := hgood i
    rw [hs, hs']
  have hinj2 : Function.Injective
      (fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => gT Fr Dt.nL i.val) := by
    intro a b h
    apply Subtype.ext
    rw [← hpos a, ← hpos b]
    exact congrArg (posTL Fr) h
  have hvec : ∀ i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x},
      Dt.trueLet.vec (gT Fr Dt.nL i.val) = (Letters.mk fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => LZ.vec i.val).vec i := by
    intro i
    obtain ⟨s, hs, hs'⟩ := hgood i
    rw [hs, trueLet_vec Dt hV hsgn, hs']
  have hmem : ∀ i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x},
      gT Fr Dt.nL i.val ∈ S ↔ i ∈ {i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} | i.val ∈ Sz} := by
    intro i
    obtain ⟨s, hs, hs'⟩ := hgood i
    rw [hs, hS s, hs']
    rfl
  have hR : Rn Fr Dt.nL (rename (fun v : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} × Fin K => (v.1.val, v.2)) A') =
      rename (fun v : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} × Fin K => (gT Fr Dt.nL v.1.val, v.2))
        (MvPolynomial.map (algebraMap O (KK O)) A') := by
    unfold Rn
    rw [map_rename, rename_rename]
    rfl
  apply le_of_eq
  rw [hR]
  unfold lam1S
  rw [symbolGeneratorData.md_sDegs_rename (fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => gT Fr Dt.nL i.val) hinj2
      (Letters.mk fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => LZ.vec i.val) Dt.trueLet
      {i | i.val ∈ Sz} S hvec hmem,
    Joints.StandardMonomialSpace.sDegs_map _ hinj,
    symbolGeneratorData.md_sDegs_rename (fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => i.val) Subtype.val_injective
      (Letters.mk fun i : {x : ℤ // x ∈ Fr.letters (segZ j) ∧ ¬ Fr.IsW (segZ j) x} => LZ.vec i.val) LZ
      {i | i.val ∈ Sz} Sz (fun _ => rfl) (fun _ => Iff.rfl)]
end Formalism.MainNotions.NormalSetCounting
