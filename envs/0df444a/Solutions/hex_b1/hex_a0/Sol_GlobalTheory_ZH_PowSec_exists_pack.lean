-- Prove2me | solution 1 for GlobalTheory.ZH.PowSec.exists_pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:55:20.800876+00:00
-- url     : https://prove2.me/submissions/134078b1-b539-4ec6-83ae-e0aa0f8da0ca

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_e7.hex_a7.Thm_GlobalTheory_FibreLinInd_linearIndependent_on_fibres_of_closedPoints
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_2a.hex_a1.Thm_GlobalTheory_ZH_MinorModel_locallyOfFiniteType_int
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_ZH_PowSec_GV_of_one
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_da.hex_63.Thm_GlobalTheory_ZH_PowSec_le_w
import Theorems.hex_4d.hex_e5.Thm_GlobalTheory_ZH_PowSec_val_unit_ne
import Theorems.hex_03.hex_c4.Thm_GlobalTheory_ZH_RatModel_locallyOfFiniteType_int
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_jacobsonSpace_of_locallyOfFiniteType_int
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_2b.hex_25.Thm_P2M_GlobalTheory_ZH_PowSec_exists_data__5b7b4fb98bc7
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}
namespace GlobalTheory.ZH.PowSec
theorem _root_.solution [ArithBase o Ω] (hS : S.Over₀ M U₀) {EE : M.Lat S.J} (hQ : Q.SecO EE) {W : M.Z.Opens}
    (haff : IsAffineOpen W) (hW : (W : Set M.Z).Nonempty) {b : Matrix S.J S.J Ω} {d : Ω} (hd : d ≠ 0)
    (hb : ∀ z ∈ W, EE.E z = Submodule.span (M.O z) (Set.range b))
    (hA : ∀ z ∈ W, (∀ i, (b i ⬝ᵥ S.ev 0) / d ∈ M.O z) ∧
      ∃ i, (b i ⬝ᵥ S.ev 0) / d ≠ 0 ∧ ((b i ⬝ᵥ S.ev 0) / d)⁻¹ ∈ M.O z) :
    ∃ (O : LB (Q.G.hom ⁻¹ᵁ W).toScheme) (τ : S.J → O.Sec), O.IsLB ∧ ⨆ i, nonzeroLocus (τ i) = ⊤ ∧
      (∀ (a : Q.L.L.ι) (k : O.ι), ∃ u : Γ((Q.G.hom ⁻¹ᵁ W).toScheme,
          LB.wchart Q.L.L (fun _ : Fin 1 => (Q.G.hom ⁻¹ᵁ W).ι) (fun _ => a) ⊓ O.U k)ˣ,
        ∀ (K : Type) [Field K] (β : Ω →+* K) (h : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme),
        (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = spMap β ≫ M.pt → ⊤ ≤ (h ≫ (Q.G.hom ⁻¹ᵁ W).ι) ⁻¹ᵁ Q.L.L.U a →
        ⊤ ≤ h ⁻¹ᵁ O.U k →
        Ratio Q (Q.G.hom ⁻¹ᵁ W).ι τ (fun i l => b i l / d) a k K h (valF h _ u.val)) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ M.Z), Set.range x ⊆ W → ∀ c : S.J → K,
        (∀ (g : Sp K ⟶ (Q.G.hom ⁻¹ᵁ W).toScheme) (k : O.ι), (g ≫ (Q.G.hom ⁻¹ᵁ W).ι) ≫ Q.G.hom = x →
          ∑ i, c i * valF g _ ((τ i).f k) = 0) → c = 0 := by
  obtain ⟨O, τ, hO, hτ, hp, hind, -⟩ := hQ W b haff hb
  refine ⟨O, τ, hO, hτ, exists_local hS hW hO hτ (fun a k K _ β h h1 h2 h3 => ?_) (fun z hz => ?_), ?_⟩
  · obtain ⟨g, r, jP, g1, g2, g3, gj⟩ := exists_data' Q hS.ne _ β h1
    obtain ⟨c, hc, H⟩ := hp K β g h r jP k g2 g1.symm g3 ((top_le_preimage_iff _ _).1 gj)
      ((top_le_preimage_iff _ _).1 h3)
    have z1 := zpow_ne_zero (S.N : ℤ) (val_unit_ne g (le_w Q gj (g1 ▸ h2)) (Q.w.s (fun _ => jP, fun _ => a)))
    have z2 : β d ≠ 0 := (map_ne_zero β).2 hd
    refine ⟨c / β d / _, div_ne_zero (div_ne_zero hc z2) z1, fun i => GV.of_one h2 g1 g2 g3 gj ?_⟩
    simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, H]
    field_simp
  · have e : ∀ i, (fun l => b i l / d) ⬝ᵥ S.ev 0 = (b i ⬝ᵥ S.ev 0) / d := fun i => by
      simp only [dotProduct, div_mul_eq_mul_div, Finset.sum_div]
    simpa only [e] using hA z hz
  · intro K _ _ x hx c hc
    have := ArithBase.ft (o := o) (Ω := Ω)
    have := MinorModel.locallyOfFiniteType_int M
    have := jacobsonSpace_of_locallyOfFiniteType_int (M.s ≫ spMap (algebraMap ℤ o))
    have := Q.semi.smooth
    have hp' : Q.G.hom ∣_ W ≫ W.ι = (Q.G.hom ⁻¹ᵁ W).ι ≫ Q.G.hom := morphismRestrict_ι _ _
    let e := Fintype.equivFin S.J
    have hl : ∀ {K : Type} [Field K] (x : Sp K ⟶ M.Z), Set.range x ⊆ W → ∃ x' : Sp K ⟶ W.toScheme, x' ≫ W.ι = x :=
      fun x hx => ⟨IsOpenImmersion.lift W.ι x (by rwa [Scheme.Opens.range_ι]), IsOpenImmersion.lift_fac _ _ _⟩
    have hr : ∀ {K : Type} [Field K] (x : Sp K ⟶ W.toScheme), Set.range x = {x (IsLocalRing.closedPoint K)} :=
      fun x => Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
        rintro _ ⟨w, rfl⟩; exact congrArg x (Subsingleton.elim (α := PrimeSpectrum _) _ _)⟩
    obtain ⟨x, rfl⟩ := hl x hx
    have key := FibreLinInd.linearIndependent_on_fibres_of_closedPoints _ _
      (W.ι ≫ M.s ≫ spMap (algebraMap ℤ o)) (Q.G.hom ∣_ W) O hO _ (fun i => τ (e.symm i)) (fun z hz => by
        have h1 : IsClosed ({W.ι z} : Set M.Z) := isClosed_singleton_of_isLocallyClosed_singleton (by
          have := hz.isLocallyClosed.image W.ι.isOpenEmbedding.isInducing
            W.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
          rwa [Set.image_singleton] at this)
        obtain ⟨K, _, y, hy, H⟩ := hind (W.ι z) z.2 h1
        obtain ⟨y, rfl⟩ := hl y (by rw [hy]; exact Set.singleton_subset_iff.2 z.2)
        have h2 : y (IsLocalRing.closedPoint K) = z := W.ι.isOpenEmbedding.injective
          (show (y ≫ W.ι) _ ∈ ({W.ι z} : Set M.Z) from hy ▸ ⟨_, rfl⟩)
        refine ⟨K, inferInstance, y, h2 ▸ hr y, fun c hc => ?_⟩
        have := H (c ∘ e) fun g k hg => by
          rw [← hc g k ((cancel_mono W.ι).1 (by rw [Category.assoc, hp', hg])), ← e.sum_comp]
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact funext fun i => by simpa using congrFun this (e.symm i)) _ K x (hr x) (c ∘ e.symm) (fun g k hg => by
        rw [← hc g k (by rw [Category.assoc, ← hp', ← Category.assoc, hg])]
        exact e.symm.sum_comp fun i => c i * valF g _ ((τ i).f k))
    exact funext fun i => by simpa using congrFun key (e i)
end GlobalTheory.ZH.PowSec
