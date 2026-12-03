-- Prove2me | solution 1 for GlobalTheory.ClosedPol.isCPMap_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:18.044453+00:00
-- url     : https://prove2.me/submissions/380fc13b-5937-4668-a9c0-e6e9a890ff49

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_UU_toBase_mul_pullback
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ClosedPol
namespace GlobalTheory.ClosedPol
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : PreU I D A G) (e : ℕ) {rig hL hr c s h₁ h₂ h₃}
    (H : IsCPMap (G' := thickObj R I e G) ⟨⟨U.P.L.L.pull (pullback.fst G.hom (thick R I e)), rig, hL, hr⟩, c, s, h₁, h₂, h₃⟩
      U.P (thick R I e) (pullback.fst G.hom (thick R I e)) pullback.condition (pullIso _ _)) :
    IsCPMap (G' := thickObj R I e G) ⟨⟨U.P.L.L.pull (pullback.fst G.hom (thick R I e)), rig, hL, hr⟩, c, s, h₁, h₂, h₃⟩
      (CP.ofDegPre hG D) (thick R I e) ((U.gt e).q.left ≫ pullback.fst D.P.A.hom (thick R I e)) (Over.w (U.gt e).pG)
      (U.w e) := by
  have := (U.gt e).q_hom
  refine ⟨fun T x y => ?_, U.w_gen e, fun T z J' J hJ' hJ W hW => ?_⟩
  · have := toBase_mul_pullback D.P.A (thick R I e) T (x ≫ (U.gt e).q) (y ≫ (U.gt e).q)
    rw [← MonObj.mul_comp] at this
    have a : ∀ x : T ⟶ thickObj R I e G, toBase (Over.w (U.gt e).pG) x =
        toBase (A := D.P.A) (g := pullback.fst D.P.A.hom (thick R I e)) pullback.condition (x ≫ (U.gt e).q) :=
      fun x => Over.OverMorphism.ext (Category.assoc _ _ _).symm
    exact (a _).trans (this.trans (congrArg₂ (· * ·) (a x) (a y)).symm)
  obtain ⟨N, hN⟩ := exists_good_pt U.P.L.isLB z
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : (T ⟶ thickObj R I e G) → (T.left.presheaf.stalk z)ˣ, ∀ x, W₀ x = gw (U.w e) x.left z
    (J (x.left ≫ (U.gt e).pG.left)) (fun _ => N (x.left ≫ (fstG I e G).left)) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (T ⟶ thickObj R I e G) → (T.left.presheaf.stalk z)ˣ, ∀ x, V x =
    gw (pullIso U.P.L.L (pullback.fst G.hom (thick R I e))) x.left z
      (N (x.left ≫ pullback.fst G.hom (thick R I e))) (J' x.left) := ⟨_, fun _ => rfl⟩
  obtain ⟨a₁, a₂, a₃⟩ := U.w_vals e T z N J hN hJ W₀ hW₀
  obtain ⟨b₁, b₂, b₃⟩ := H.vals T z J' N hJ' hN V hV
  have hW' : ∀ x, W x = W₀ x * V x := fun x => by
    have g := (isGen_iff _).1 (U.w_gen e) _ x.left z (J (x.left ≫ (U.gt e).pG.left)) (J (x.left ≫ (U.gt e).pG.left))
      (fun _ => N (x.left ≫ (fstG I e G).left)) (J' x.left) (hJ (x.left ≫ (U.gt e).pG.left))
      (hJ (x.left ≫ (U.gt e).pG.left)) (mem_pull.2 (hN (x.left ≫ (fstG I e G).left))) (hJ' x.left)
    rw [gm_self D.P.isLB _ z (hJ (x.left ≫ (U.gt e).pG.left)), _root_.one_mul] at g
    have g' : W₀ x = (V x)⁻¹ * W x := (hW₀ x).trans (g.trans (congrArg₂ (fun a b => a⁻¹ * b) (hV x).symm (hW x).symm))
    rw [g', mul_comm, mul_inv_cancel_left]
  refine ⟨?_, fun x => ?_, fun x y u => ?_⟩
  · rw [hW', _root_.mul_assoc]
    exact a₁.trans (congrArg (W₀ 1 * ·) b₁)
  · rw [hW', hW', ← _root_.mul_assoc, _root_.mul_assoc (W₀ x⁻¹)]
    exact (congrArg (· * V x) (a₂ x)).trans ((_root_.mul_assoc _ _ _).trans (congrArg (W₀ x⁻¹ * ·) (b₂ x)))
  · have key : ∀ C C' C'' : (T.left.presheaf.stalk z)ˣ,
        C * W₀ (x * y) * W₀ (x * u) * W₀ (y * u) * W₀ 1 = W₀ (x * y * u) * W₀ x * W₀ y * W₀ u * C' →
        C' * V (x * y) * V (x * u) * V (y * u) * V 1 = V (x * y * u) * V x * V y * V u * C'' →
        C * W (x * y) * W (x * u) * W (y * u) * W 1 = W (x * y * u) * W x * W y * W u * C'' := fun C C' C'' a b => by
      simp only [hW']
      apply Additive.ofMul.injective
      have a' := congrArg Additive.ofMul a
      have b' := congrArg Additive.ofMul b
      simp only [ofMul_mul] at a' b' ⊢
      linear_combination (norm := abel) a' + b'
    exact key _ _ _ (a₃ x y u) (b₃ x y u)
end GlobalTheory.ClosedPol
