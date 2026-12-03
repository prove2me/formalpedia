-- Prove2me | solution 1 for GlobalTheory.exists_siegPre_of_fullObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:19.525879+00:00
-- url     : https://prove2.me/submissions/934f50d8-e40d-41f1-ac26-0ac700e07995

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfCharZero
import Theorems.hex_e7.hex_31.Thm_GlobalTheory_FullSiegel_cls_lam_pull
import Theorems.hex_f3.hex_ad.Thm_GlobalTheory_FullSiegel_lam_symm
import Theorems.hex_b0.hex_33.Thm_GlobalTheory_FullSiegel_eq_one_of_lam_triv
import Theorems.hex_fe.hex_85.Thm_GlobalTheory_FullSiegel_cls_diag
import Theorems.hex_f3.hex_c7.Thm_GlobalTheory_FullSiegel_weilIs_sq
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_FullSiegel_exists_geomPt
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_FullSiegel_smoothOfRelativeDimension_of_charZero
import Theorems.hex_97.hex_78.Thm_GlobalTheory_FullSiegel_unitOn_pull
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_FullSiegel_unitOn_injective
import Theorems.hex_52.hex_11.Thm_GlobalTheory_FullSiegel_onto_of_card
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_FullSiegel_exists_eq_smul_of_dvd
import Theorems.hex_83.hex_0f.Thm_GlobalTheory_FullSiegel_isPrimitiveRoot_zeta
import Theorems.hex_b0.hex_4e.Thm_GlobalTheory_FullSiegel_isPrimitiveRoot_map
import Theorems.hex_4f.hex_90.Thm_GlobalTheory_FullSiegel_rt_sq
import Theorems.hex_35.hex_f3.Thm_GlobalTheory_FullSiegel_isGrpPullback_id
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f1.hex_dd.Thm_GlobalTheory_PairingLocus_exists_clopen_of_isLocallyNoetherian
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
noncomputable section
open GlobalTheory
open CechPic FullSiegel
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N p : ℕ) (O : Type) [CommRing O] (b : RZ H n N →+* O) (z : ZP p N →+* O) (T : Scheme.{0}) (sT : T ⟶ Sp O) (t : SAB H T) (lev : D.La → (𝟙_ (Over T) ⟶ t.G)) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), Odd N → IsUnit (N : O) → z (zetaZP p N) = b (RZ.ze H n N) → IsLocallyNoetherian T → (∀ x : T, ∃ ξ : T, ξ ⤳ x ∧ CharZero (T.residueField ξ)) → (∀ x y, D.EF (bas x) (bas y) = omegaStd x y) → FullObj D (sT ≫ spMap b) t lev → ∃ (o : SiegPre g N (zetaZP p N) (sT ≫ spMap z)) (φ : o.A.left ⟶ t.G.left) (φ₂ : (G2 o.A).left ⟶ (G2 t.G).left), o.Principal ∧ IsGrpPullback o.A t.G (𝟙 T) φ ∧ IsSquare φ φ₂ ∧ LBIso o.P ((abelian₂ t.G t.PP.L).pull φ₂) ∧ ∀ u, (o.lev u).left ≫ φ = (lev (bas u)).left := by
  intro hL _ E _ _ _ H D n N p O _ b z T sT t lev g bas hodd hNO hz _ hgen hbas F
  have hN : N ≠ 0 := hodd.pos.ne'
  have hA : IsAbelianScheme t.G := ⟨t.semi.comm, t.semi.smooth, F.proper, t.semi.geomConnected⟩
  have hLB := t.PP.isLB
  have pt : ∀ {k : Type} [Field k] (x : Sp k ⟶ T), ∃ w : O →+* k, x ≫ sT = spMap w := fun x =>
    ⟨(Spec.preimage (x ≫ sT)).hom, (Spec.map_preimage (x ≫ sT)).symm⟩
  have geo := fun (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (x : Sp k ⟶ T) (w : O →+* k)
    (hw : x ≫ sT = spMap w) => F.geom k x (w.comp b) (by rw [spMap_comp, reassoc_of% hw])
  have hd : SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q)) t.G.hom := by
    have := hA.smooth
    have := hA.geomConnected
    refine smoothOfRelativeDimension_of_charZero _ _ hgen fun k _ _ _ x m hm => ?_
    obtain ⟨w, hw⟩ := pt x
    exact ObjDim.dim_eq_of_detCond D t.act x (by rw [← map_pow, rt_sq, map_neg, map_natCast]) (geo k x w hw).1 hm
  let P : Out.PolAV T :=
    { A := t.G, isAb := hA, g := _, smoothDim := hd, L := t.PP.L, isLB := hLB, rigid := ObjDim.rigidified,
      sym := ObjDim.sym, ample := F.ample, ktriv := F.ktriv }
  let Φ : Multiplicative D.La →* (𝟙_ (Over T) ⟶ t.G) := MonoidHom.mk' (fun a => lev a.toAdd) fun a c => F.add _ _
  have tors : ∀ a, lev a ^ N = 1 := fun a => (map_pow Φ (Multiplicative.ofAdd a) N).symm.trans (F.ker a)

  have ζN : zetaZP p N ^ N = 1 := Subtype.ext (isPrimitiveRoot_zeta hN).pow_eq_one
  let u : Oˣ := Units.ofPowEqOne (z (zetaZP p N)) N (by rw [← map_pow, ζN, map_one]) hN
  have uN : u ^ N = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    change z (zetaZP p N) ^ N = 1
    rw [← map_pow, ζN, map_one])
  have hNT : IsUnit (N : Γ(T, ⊤)) := by
    have := (hNO.map (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom).map sT.appTop.hom
    rwa [map_natCast, map_natCast] at this

  have weil : ∀ (k : Type) [Field k] (x : Sp k ⟶ T) (w : O →+* k), x ≫ sT = spMap w → ∀ a c,
      Out.WeilIs t.G t.PP.L N (toUnit (Over.mk x) ≫ lev a) (toUnit _ ≫ lev c)
        (unitOn (Units.map w.toMonoidHom u ^ D.EF a c)) := by
    intro k _ x w hw a c
    obtain ⟨U, hU, H'⟩ := PairingLocus.exists_clopen_of_isLocallyNoetherian hL T P N (𝟙_ _) (lev a) (lev c)
      (Units.map sT.appTop.hom.toMonoidHom (unitOn (u ^ D.EF a c))) hNT (tors a) (tors c) (by
        rw [← map_pow, unitOn, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, uN,
          one_zpow, map_one, map_one])
    have all : ∀ y, y ∈ U := fun y => by
      obtain ⟨ξ, hξ, h0⟩ := hgen y
      obtain ⟨k', _, _, _, x', hx'⟩ := exists_geomPt ξ h0
      obtain ⟨w', hw'⟩ := pt x'
      obtain ⟨-, I, hζ, hev⟩ := geo k' x' w' hw'
      have e : I.ζ N = Units.map w'.toMonoidHom u := Units.ext (hζ.trans (congrArg w' hz.symm))
      have i := I.isom N (Nat.pos_of_ne_zero hN) a c
      rw [← hev, ← hev, e, ← map_zpow, ← unitOn_pull sT x' w' hw'] at i
      exact hξ.mem_closed hU ((H' _ (toUnit (Over.mk x'))).1 i ⟨(default : PrimeSpectrum k'), hx' _⟩)
    rw [← map_zpow, ← unitOn_pull sT x w hw]
    exact (H' _ (toUnit (Over.mk x))).2 fun y _ => all y
  have hΔ := cls_diag hL.mulPull P
  have hΔ' := pull_isLB (isLB_lam hLB) (lift (𝟙 t.G) (𝟙 t.G)).left

  have ker : ∀ (k : Type) [Field k] (x : Sp k ⟶ T) (a : Fin g ⊕ Fin g → ℤ),
      toUnit (Over.mk x) ≫ lev (bas a) = 1 ↔ ∃ c, a = N • c := by
    intro k _ x a
    refine ⟨fun h => exists_eq_smul_of_dvd fun c => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := pt x
      have i := weil k x w hw (bas a) (bas c)
      rw [h, hbas] at i
      have i₂ := (hL.weil T P N (Over.mk x)).2.1 _ _ _ _ _ i i
      rw [_root_.mul_one] at i₂
      have e := unitOn_injective ((mul_eq_left.1
        (CommutatorPairing.weilIs_unique hL.globalFns hA hLB i₂ i)).trans (map_one _).symm)
      have hk : (N : k) ≠ 0 := by simpa using (hNO.map w).ne_zero
      have pr : IsPrimitiveRoot (Units.map w.toMonoidHom u) N :=
        IsPrimitiveRoot.coe_units_iff.1 (isPrimitiveRoot_map hk (w.comp z))
      exact (pr.zpow_eq_one_iff_dvd _).1 e
    · rintro ⟨c, rfl⟩
      rw [map_nsmul, F.ker, MonObj.comp_one]
  refine ⟨{ A := t.G, ab := hA, P := abelian₂ t.G t.PP.L, isLB := isLB_lam hLB
            rig₁ := (cls_eq_zero_iff (pull_isLB (isLB_lam hLB) _)).1 ((cls_lam_pull hLB _ _).trans (lam_one_left _ _))
            rig₂ := (cls_eq_zero_iff (pull_isLB (isLB_lam hLB) _)).1 ((cls_lam_pull hLB _ _).trans (lam_one_right _ _))
            symm := lam_symm hLB
            lev := fun a => lev (bas a)
            lev_add := fun a c => by rw [map_add, F.add]
            lev_tors := fun a => tors _
            geom := ?_ }, 𝟙 _, 𝟙 _, ⟨?_, eq_one_of_lam_triv hLB P.rigid F.ktriv⟩, isGrpPullback_id _,
    ⟨by simp, by simp⟩, ?_, fun a => Category.comp_id _⟩
  · intro k _ _ x β v hx hv
    obtain ⟨w, hw⟩ := pt x
    obtain rfl : β = w.comp z := by
      rw [reassoc_of% hw, ← spMap_comp] at hx
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hx.symm)
    obtain rfl : v = Units.map w.toMonoidHom u := Units.ext hv
    refine ⟨ker k x, ?_, fun a c => ?_⟩
    · obtain ⟨ξ, -, h0⟩ := hgen (x (default : PrimeSpectrum k))
      obtain ⟨k', _, _, _, x', -⟩ := exists_geomPt ξ h0
      obtain ⟨w', hw'⟩ := pt x'
      obtain ⟨-, I, -, hev⟩ := geo k' x' w' hw'
      have card := (hL.mulN T P N hodd.pos).2.2.2.2
      refine onto_of_card (pow_ne_zero _ hN) (l := fun a => toUnit (Over.mk x') ≫ lev (bas a))
        (fun a c => by rw [map_add, F.add, MonObj.comp_mul]) (fun a c => by rw [map_add, F.add, MonObj.comp_mul])
        (fun a => (ker k' x' a).trans (ker k x a).symm)
        (fun a => by rw [← MonObj.comp_pow, tors, MonObj.comp_one]) (fun y => ?_)
        (card k' x' (Nat.cast_ne_zero.2 hN)) (card k x (by simpa using (hNO.map w).ne_zero))
      rw [I.onto N hodd.pos, bas.surjective.exists]
      simp only [hev]
    · have i := weilIs_sq hL.globalFns hA hLB hΔ' hΔ (weil k x w hw (bas a) (bas c))
      rwa [unitOn, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, hbas] at i
  · have R := relAmple_finite_pow_iso T t.G t.G (𝟙 _) t.PP.L 2 two_pos hA hA hLB (inferInstanceAs (IsFinite (𝟙 _)))
    have R' := relAmple_finite_pow_iso T t.G t.G (𝟙 _) (lbPow t.PP.L 2) 2 two_pos hA hA (isLB_lbPow hLB 2)
      (inferInstanceAs (IsFinite (𝟙 _)))
    exact R'.2.2.2 _ hΔ' ((cls_eq_iff (isLB_lbPow hLB 2) hΔ').1 ((cls_lbPow hLB 2 _).trans hΔ.symm))
      (R.2.1.2 F.ample)
  · exact (cls_eq_iff (isLB_lam hLB) (pull_isLB (isLB_lam hLB) _)).1 (pull_id _).symm
end GlobalTheory
