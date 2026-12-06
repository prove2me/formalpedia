-- Prove2me | solution 1 for GlobalTheory.TriangularFrames.IsTriangular.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:38.697405+00:00
-- url     : https://prove2.me/submissions/2221472b-a84b-4df0-9dc8-1284a5756eac

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_11.hex_27.Thm_GlobalTheory_TriangularFrames_IsTriangular_repr_eq
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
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
import Theorems.hex_f4.hex_be.Thm_GlobalTheory_VB_IsFrame_repr_resM
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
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


section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
namespace GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
private theorem coord_resM_eq_resG_coord {L : LB C} {V W : C.Opens} (h : W ≤ V) (s : Γ(toMod L, V)) (i : L.ι) :
    LB.coord (resM (toMod L) h s) i = resG C (inf_le_inf_right _ h) (LB.coord s i) := by rfl
end GlobalTheory.TriangularFrames
namespace GlobalTheory.TriangularFrames
end GlobalTheory.TriangularFrames
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
namespace GlobalTheory.TriangularFrames
namespace IsTriangular
theorem _root_.solution (H : IsTriangular v rk e g) (hv : ∀ j, IsFrame (v j))
    {S : Finset α} {a : α} (ha' : ∀ b ∈ S, rk b ≤ rk a)
    (u : ∀ j j', Γ(C, T j ⊓ T j')ˣ) (hu : ∀ j j', g a j j' = u j j') :
    ∃ φ : (sub hv e S).toMod ⟶ toMod ⟨J, T, u⟩, ∀ (V : C.Opens) (s : Γ((sub hv e S).toMod, V))
      (j : J) (W : C.Opens) (h₁ : W ≤ V) (h₂ : W ≤ T j),
      resG C (le_inf h₁ h₂) (LB.coord (φ.app V s) j) =
        ((hv j).basis h₂).repr (resM F h₁ ((sub hv e S).incl.app V s)) (e j a) := by
  let f : ∀ V : C.Opens, Γ((sub hv e S).toMod, V) → ∀ j, Γ(C, V ⊓ T j) := fun V s j =>
    ((hv j).basis (inf_le_right : V ⊓ T j ≤ T j)).repr
      (resM F inf_le_left ((sub hv e S).incl.app V s)) (e j a)
  have hf : ∀ (V : C.Opens) (s : Γ((sub hv e S).toMod, V)),
      f V s ∈ secOn (⟨J, T, u⟩ : LB C) V := by
    intro V s i j
    have hW₁ : V ⊓ T i ⊓ T j ≤ V := inf_le_left.trans inf_le_left
    have hW₂ : V ⊓ T i ⊓ T j ≤ T i := inf_le_left.trans inf_le_right
    have hW₃ : V ⊓ T i ⊓ T j ≤ T j := inf_le_right
    have hy : resM F hW₁ ((sub hv e S).incl.app V s) ∈ spn v e S j hW₃ :=
      (sub hv e S).incl_app_mem s j _ hW₁ hW₃
    have key := H.repr_eq hv ha' i j hW₂ hW₃ hy
    rw [hu] at key
    have e1 : resG C (inf_le_left : V ⊓ T i ⊓ T j ≤ V ⊓ T i) (f V s i) =
        ((hv i).basis hW₂).repr (resM F hW₁ ((sub hv e S).incl.app V s)) (e i a) := by
      simp only [f]
      rw [← IsFrame.repr_resM, resM_resM]
    have e2 : resG C (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          V ⊓ T i ⊓ T j ≤ V ⊓ T j) (f V s j) =
        ((hv j).basis hW₃).repr (resM F hW₁ ((sub hv e S).incl.app V s)) (e j a) := by
      simp only [f]
      rw [← IsFrame.repr_resM, resM_resM]
    exact e1.trans (key.trans (congrArg _ e2.symm))
  let hlin : ∀ V : C.Opens, Γ((sub hv e S).toMod, V) →ₗ[Γ(C, V)] Γ(toMod (⟨J, T, u⟩ : LB C), V) :=
    fun V =>
    { toFun := fun s => LB.mkSec (f V s) (hf V s)
      map_add' := fun s t => by
        refine GlobalTheory.LB.sec_ext fun j => ?_
        rw [GlobalTheory.LB.coord_add, GlobalTheory.LB.coord_mkSec, GlobalTheory.LB.coord_mkSec, GlobalTheory.LB.coord_mkSec]
        simp only [f, map_add, Finsupp.add_apply]
      map_smul' := fun c s => by
        refine GlobalTheory.LB.sec_ext fun j => ?_
        rw [RingHom.id_apply, GlobalTheory.LB.coord_smul, GlobalTheory.LB.coord_mkSec, GlobalTheory.LB.coord_mkSec]
        simp only [f]
        rw [← GlobalTheory.QCoh.appLinear_apply (sub hv e S).incl, map_smul, GlobalTheory.QCoh.appLinear_apply, resM_smul,
          map_smul, Finsupp.smul_apply, smul_eq_mul] }
  refine ⟨GlobalTheory.LB.homOfLinear hlin ?_, ?_⟩
  · intro V W h s
    refine GlobalTheory.LB.sec_ext fun j => ?_
    change LB.coord (LB.mkSec (f W (resM _ h s)) (hf W _)) j =
      LB.coord (resM (toMod (⟨J, T, u⟩ : LB C)) h (LB.mkSec (f V s) (hf V s))) j
    rw [coord_resM_eq_resG_coord, GlobalTheory.LB.coord_mkSec, GlobalTheory.LB.coord_mkSec]
    simp only [f]
    rw [app_resM, resM_resM, ← IsFrame.repr_resM, resM_resM]
  · intro V s j W h₁ h₂
    rw [GlobalTheory.LB.homOfLinear_app]
    rw [show hlin V s = LB.mkSec (f V s) (hf V s) from rfl, GlobalTheory.LB.coord_mkSec]
    simp only [f]
    rw [← IsFrame.repr_resM, resM_resM]
end IsTriangular
end GlobalTheory.TriangularFrames
