-- Prove2me | solution 1 for GlobalTheory.TriangularFrames.exists_isCohSub_deg_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:56:10.784899+00:00
-- url     : https://prove2.me/submissions/3b2189bf-57e5-4c76-8b1e-e3350a93aebe

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_35.hex_c5.Thm_GlobalTheory_TriangularFrames_IsTriangular_mem_sub_iff
import Theorems.hex_08.hex_5b.Thm_GlobalTheory_TriangularFrames_IsTriangular_isVB
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_TriangularFrames_isLB_refine
import Theorems.hex_aa.hex_95.Thm_GlobalTheory_TriangularFrames_lbIso_refine
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_TriangularFrames_IsTriangular_deg_insert
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_76.hex_8a.Thm_GlobalTheory_VB_Sub_mem_sec_iff
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_VB_deg_eq_zero_of_isZero
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_VB_isVB_zero_iff
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
namespace GlobalTheory.TriangularFrames
theorem _root_.solution (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)]
    [IsIntegral C] (hC : IsProjCurve k C) (F : C.Modules) (J : Type) (T : J → C.Opens)
    (hT : ⨆ j, T j = ⊤) (κ : J → Type) [∀ j, Fintype (κ j)] (v : ∀ j, κ j → Γ(F, T j))
    (hv : ∀ j, IsFrame (v j)) (α : Type) [Fintype α] (rk : α → ℕ) (e : ∀ j, α ↪ κ j)
    (M : α → LB C) (hM : ∀ a, (M a).IsLB) (idx : ∀ a, J → (M a).ι)
    (hle : ∀ a j, T j ≤ (M a).U (idx a j))
    (H : ∀ j j' a, ∃ cf : α → Γ(C, T j ⊓ T j'),
      cf a = resG C (inf_le_inf (hle a j) (hle a j')) ((M a).g (idx a j) (idx a j')).val ∧
      (∀ b, b ≠ a → rk a ≤ rk b → cf b = 0) ∧
      GlobalTheory.Twist.resM F inf_le_right (v j' (e j' a)) =
        ∑ b, cf b • GlobalTheory.Twist.resM F inf_le_left (v j (e j b)))
    (S : Finset α) (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) :
    ∃ (G : C.Modules) (i : G ⟶ F), IsCohSub i ∧ deg k G = ∑ a ∈ S, degLB k (M a) ∧
      ∀ (j : J) (V : C.Opens) (h : V ≤ T j) (x : Γ(F, V)), (∃ y, i.app V y = x) ↔
        x ∈ Submodule.span Γ(C, V) ((fun a => GlobalTheory.Twist.resM F h (v j (e j a))) '' (S : Set α)) := by
  classical
  let g : α → ∀ j j', Γ(C, T j ⊓ T j') := fun a j j' =>
    resG C (inf_le_inf (hle a j) (hle a j')) ((M a).g (idx a j) (idx a j')).val
  have HT : IsTriangular v rk e g := H
  refine ⟨(sub hv e S).toMod, (sub hv e S).incl, ⟨inferInstance, (HT.isVB hT hv hS).isFiniteQC⟩, ?_,
    fun j V h x => ((sub hv e S).mem_sec_iff).symm.trans (HT.mem_sub_iff hv hS j h)⟩
  have key : ∀ n, ∀ S : Finset α, S.card = n → (∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) →
      deg k (sub hv e S).toMod = ∑ a ∈ S, degLB k (M a) := by
    intro n
    induction n with
    | zero =>
      intro S hS0 hS
      obtain rfl := Finset.card_eq_zero.1 hS0
      rw [Finset.sum_empty]
      have h0 := HT.isVB hT hv (S := ∅) (by simp)
      rw [Finset.card_empty] at h0
      exact deg_eq_zero_of_isZero k (isVB_zero_iff.1 h0)
    | succ n ih =>
      intro S hSn hS
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨a, haS, hamax⟩ := S.exists_max_image rk hne
      have hS'cl : ∀ c ∈ S.erase a, ∀ b, rk b < rk c → b ∈ S.erase a := by
        intro c hc b hb
        have hcS := Finset.mem_of_mem_erase hc
        refine Finset.mem_erase.2 ⟨?_, hS c hcS b hb⟩
        rintro rfl
        exact absurd (hamax c hcS) (not_le.2 hb)
      have hins : insert a (S.erase a) = S := Finset.insert_erase haS
      have hcard : (S.erase a).card = n := by rw [Finset.card_erase_of_mem haS]; omega
      let u : ∀ j j', Γ(C, T j ⊓ T j')ˣ := fun j j' =>
        res (inf_le_inf (hle a j) (hle a j')) ((M a).g (idx a j) (idx a j'))
      have hu : ∀ j j', g a j j' = u j j' := fun j j' => (GlobalTheory.LB.val_res _ _).symm
      have hLa : LB.IsLB (⟨J, T, u⟩ : LB C) := isLB_refine hT (hM a) (idx a) (hle a)
      have hd := HT.deg_insert hC hT hv (Finset.notMem_erase a S)
        (fun b hb => hamax b (Finset.mem_of_mem_erase hb)) hS'cl (by rw [hins]; exact hS) u hu hLa
      rw [hins] at hd
      rw [hd, ih (S.erase a) hcard hS'cl, ← Finset.sum_erase_add S _ haS]
      congr 1
      exact degLB_congr hLa (hM a) (lbIso_refine (hM a) (idx a) (hle a))
  exact key _ S rfl hS
end GlobalTheory.TriangularFrames
