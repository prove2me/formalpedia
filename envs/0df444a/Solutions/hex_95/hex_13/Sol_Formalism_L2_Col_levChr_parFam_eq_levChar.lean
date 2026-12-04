-- Prove2me | solution 1 for Formalism.L2.Col.levChr_parFam_eq_levChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:29:38.624761+00:00
-- url     : https://prove2.me/submissions/369c7d75-a59b-40af-814c-c70121cb0c3d

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Theorems.hex_98.hex_4f.Thm_Formalism_L2_Col_levRed_apply
import Theorems.hex_6f.hex_18.Thm_Formalism_L2_Col_blockZero_eq_restrictedBlock
import Theorems.hex_40.hex_bf.Thm_Formalism_L2_Col_mem_HPar_iff
import Theorems.hex_5a.hex_b2.Thm_Formalism_L2_Col_rld_blkDet_eq
import Theorems.hex_8d.hex_bf.Thm_Formalism_L2_Col_rld_ofLocal_chi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b0.hex_60.Thm_Formalism_L2_DIV_levChar_apply
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
section Mem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
end Mem
section Fin
variable {κ : Type} [CommRing κ] {n r : ℕ}
private theorem mem_blockTri_blk2_of_mem_blockTri_blkOf {t : ℕ} {M : GL (Fin n) κ}
    (hM : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t)) : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) := by
  have hM2 : (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (Formalism.L2.DIV.blkOf r t) := hM
  show (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (Formalism.L2.DIV.blk2 r)
  intro i j hij
  apply hM2
  simp only [Formalism.L2.DIV.blk2, Formalism.L2.DIV.blkOf] at hij ⊢
  split_ifs at hij ⊢ <;> first | omega | exact Nat.succ_pos _
end Fin
section Cmp
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable (hc : Formalism.BasicNotions.CMData F E) {n r : ℕ} [NeZero n] (h : r ≤ n) {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t)
  {SG : Finset (Pl E)} (P : LevFam E K r SG) (χ : ∀ w : SG, ℕ → (𝓞 E ⧸ w.1.asIdeal)ˣ →* Kˣ)
end Cmp
section FinCol
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
end FinCol
section Cols
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)
end Cols
section SharpFin
variable {κ K : Type} [CommRing κ] [Field K]
end SharpFin
section Sharp
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)
end Sharp
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable (hc : Formalism.BasicNotions.CMData F E) {n r : ℕ} [NeZero n] (h : r ≤ n) {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t)
  {SG : Finset (Pl E)} (P : LevFam E K r SG) (χ : ∀ w : SG, ℕ → (𝓞 E ⧸ w.1.asIdeal)ˣ →* Kˣ)
include ht hn
namespace Formalism.L2.Col
theorem _root_.solution (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h1 : x ∈ levU hc n ∅ SG (parFam h t s P χ).grp)
    (h2 : x ∈ Formalism.L2.DIV.lev hc (1 : Matrix (Fin n) (Fin n) E) (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (parDat h t s P χ)) :
    levChr (parFam h t s P χ).chr ⟨x, h1⟩ = Formalism.L2.DIV.levChar hc 1 1 (parDat h t s P χ) ⟨x, h2⟩ := by
  have e1 : (levRed hc n ∅ SG (parFam h t s P χ).grp ⟨x, h1⟩ : GLG E n SG) = fun w : SG =>
      redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x :=
    funext (levRed_apply hc n ∅ SG _ ⟨x, h1⟩)
  have hx := e1 ▸ (levRed hc n ∅ SG (parFam h t s P χ).grp ⟨x, h1⟩).2
  have k1 : levRed hc n ∅ SG (parFam h t s P χ).grp ⟨x, h1⟩ = ⟨_, hx⟩ := Subtype.ext e1
  have hw : ∀ w : SG, redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x ∈
      HPar n (𝓞 E ⧸ w.1.asIdeal) h (List.replicate s t) (P w).H :=
    fun w => (Subgroup.mem_pi _).mp hx w (Set.mem_univ w)
  have hw' := fun w : SG => (mem_HPar_iff h ht hn (P w).H).1 (hw w)
  have eL : levChr (parFam h t s P χ).chr ⟨x, h1⟩ =
      ∏ w : SG, ((P w).lam ⟨Formalism.L2.DIV.upperLeftBlock h (redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x), (hw' w).2⟩ *
        ∏ c ∈ Finset.range s, χ w c (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf r t) (c + 1)
          (redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x))) := by
    simp only [levChr, MonoidHom.comp_apply]
    rw [k1]
    unfold LevFam.chr piChar
    erw [MonoidHom.finset_prod_apply]
    refine Finset.prod_congr rfl fun w _ => ?_
    show (P w).lam (HPar0 h (List.replicate s t) (P w).H ⟨_, hw w⟩) *
      detChar (χ w) n r (List.replicate s t) ⟨_, HPar_le h _ _ (hw w)⟩ = _
    congr 1
    · congr 1
      apply Subtype.ext
      exact blockZero_eq_restrictedBlock h _ _ (mem_blockTri_blk2_of_mem_blockTri_blkOf (hw' w).1)
    · rw [detChar, MonoidHom.finset_prod_apply, List.length_replicate]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [MonoidHom.comp_apply, rld_blkDet_eq ht hn]
  have hD := (Formalism.L2.DIV.mem_lev.mp h2).2
  have eR : Formalism.L2.DIV.levChar hc 1 1 (parDat h t s P χ) ⟨x, h2⟩ =
      (∏ w : SG, (P w).lam ⟨Formalism.L2.DIV.upperLeftBlock h (redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x), (hw' w).2⟩) *
        ∏ w : SG, ∏ c ∈ Finset.range s, χ w c (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf r t) (c + 1)
          (redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 x)) := by
    rw [Formalism.L2.DIV.levChar_apply, Formalism.L2.DIV.levFn, Formalism.L2.DIV.extendOne_of_mem _ hD]
    rw [show (parDat h t s P χ).P.chi ⟨_, hD⟩ = _ from
      rld_ofLocal_chi (fun w => (P w).H) (fun w => (P w).lam) ⟨_, hD⟩]
    simp only [parDat, Finset.prod_empty, mul_one]
    congr 1
    rw [← Finset.prod_coe_sort SG]
    refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun c _ => ?_
    simp only [dif_pos w.2, Nat.add_sub_cancel, Subtype.coe_eta]
  rw [eL, eR, Finset.prod_mul_distrib]
end Formalism.L2.Col
