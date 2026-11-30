-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.norm_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:09:57.465821+00:00
-- url     : https://prove2.me/submissions/424a7e79-3a00-4638-b458-c6426d715918

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_c4.hex_d3.Thm_GlobalTheory_Ex_IntVal_valF_eq
import Theorems.hex_68.hex_52.Thm_GlobalTheory_Ex_IntVal_le_comp
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_Ex_IntVal_valF_comp
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_Ex_IntVal_le_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C}
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution [IsUltrametricDist C] (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (hI : ν.Integral S) (g : R →+* S)
    (hg : spMap S.subtype ≫ spMap g = (TF (R := R) C).hom) (χ : D.X) (J : Ideal R) (hJ : D.PsiIn χ J) (t : ℝ)
    (ht : ∀ x ∈ J, ‖(g x : C)‖ ≤ t) : ‖vF (D.psi χ) (jFK (R := R) C) ν.J‖ ≤ t := by
  have h0 : 0 ≤ t := by simpa using ht 0 J.zero_mem
  have e : spMap S.subtype ≫ spMap g ≫ (D.c χ).left = jFK (R := R) C ≫ D.xK χ := by
    rw [← Category.assoc, hg]; exact Category.assoc _ _ _
  have h1 := le_chart hI (spMap g ≫ (D.c χ).left) (by
    have w : (D.c χ).left ≫ D.P.A.hom = 𝟙 _ := Over.w (D.c χ)
    rw [Category.assoc, Category.assoc, w]
    exact (congrArg (spMap S.subtype ≫ ·) (Category.comp_id _)).trans hg)
  rw [e] at h1
  obtain ⟨_, ⟨V, hV, rfl⟩, hm, hle⟩ := (Sp R).isBasis_affineOpens.exists_subset_of_mem_open
    (a := spMap g (IsLocalRing.closedPoint S)) (u := ((D.c χ).left ⁻¹ᵁ D.P.L.U (ν.J (jFK (R := R) C ≫ D.xK χ)) : (Sp R).Opens))
    (h1 (Set.mem_univ _)) (TopologicalSpace.Opens.isOpen _)
  have hV0 : ⊤ ≤ spMap g ⁻¹ᵁ V := ((IsLocalRing.closed_point_mem_iff (U := spMap g ⁻¹ᵁ V)).1 hm).ge
  have hle' : jK R ⁻¹ᵁ V ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U
      (fun _ => ν.J (jFK (R := R) C ≫ D.xK χ)) := fun y hy => Set.mem_iInter.2 fun k => hle hy
  obtain ⟨r, hr, er⟩ := hJ (fun _ => ν.J (jFK (R := R) C ≫ D.xK χ)) V hV hle hle'
  have hV1 := le_comp S.subtype _ _ hV0
  have hV2 : ⊤ ≤ (jFK (R := R) C ≫ jK R) ⁻¹ᵁ V := by rw [hg] at hV1; exact hV1
  have hW : ⊤ ≤ jFK (R := R) C ⁻¹ᵁ LB.wchart D.P.L (K := PUnit) (fun _ => D.xK χ)
      (fun _ => ν.J (jFK (R := R) C ≫ D.xK χ)) := fun y hy => hle' (hV2 hy)
  have key : vF (D.psi χ) (jFK (R := R) C) ν.J = S.subtype (evR (spMap g) V hV0 r) := by
    rw [← valF_comp, hg]
    refine (valF_eq _ _ hW _).trans (Eq.trans ?_ (valF_eq _ _ hV2 r).symm)
    have a1 : (jFK (R := R) C ≫ jK R).appLE V ⊤ hV2 = (jK R).app V ≫ (jFK (R := R) C).appLE (jK R ⁻¹ᵁ V) ⊤ hV2 :=
      Scheme.Hom.comp_appLE _ _ _ _ _
    have a2 := (jFK (R := R) C).map_appLE (U := jK R ⁻¹ᵁ V) (V := ⊤) hV2 (homOfLE hle').op
    have a3 := congrArg (fun q => q.hom ((D.psi χ).s fun _ => ν.J (jFK (R := R) C ≫ D.xK χ)).val) a2
    have a4 := congrArg (fun q => q.hom r) a1
    refine congrArg (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom (a3.symm.trans (Eq.trans ?_ a4.symm))
    exact congrArg ((jFK (R := R) C).appLE (jK R ⁻¹ᵁ V) ⊤ hV2).hom er.symm
  rw [key]
  have : J.map (DegPre.toOpen V) ≤ ball (S.subtype.comp (evR (spMap g) V hV0)) (fun x => (hS _).1 (Subtype.prop _)) t h0 :=
    Ideal.map_le_iff_le_comap.2 fun x hx => by
      have : evR (spMap g) V hV0 (DegPre.toOpen V x) = g x := by
        have a2 := (spMap g).map_appLE hV0 (homOfLE (le_top : V ≤ ⊤)).op
        have a3 := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) a2
        refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom a3).trans ?_
        have n := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x))
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g))
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at n
        refine n.trans ?_
        simp
      show ‖S.subtype (evR (spMap g) V hV0 (DegPre.toOpen V x))‖ ≤ t
      rw [this]; exact ht x hx
  exact this hr
end GlobalTheory.Ex.IntVal
