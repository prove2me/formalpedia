-- Prove2me | solution 1 for GlobalTheory.SpecialFibreExt.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:21.853483+00:00
-- url     : https://prove2.me/submissions/f669d265-f730-4a9f-891f-5a507af14653

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
import Definitions.hex_b2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIso
import Definitions.hex_ad.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsExtBaseChange
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_57.Thm_GlobalTheory_EvenPull_pmaps_of_section
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4b.hex_3a.Thm_GlobalTheory_GtCubeCompare_cubical_clause_iff
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_de.hex_03.Thm_GlobalTheory_LevelCompat_mono_fstG
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_52.hex_05.Thm_GlobalTheory_RigidIsoCube_pmaps_of_section
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_d7.hex_13.Thm_GlobalTheory_UnifPullRig_eSec_fstG
import Theorems.hex_79.hex_54.Thm_GlobalTheory_UnifPullRig_eSec_pG
import Theorems.hex_a6.hex_c3.Thm_GlobalTheory_UnifPullRig_mono_fstG
import Theorems.hex_d2.hex_17.Thm_GlobalTheory_WCub_clause_iff
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d9.hex_37.Thm_P2M_GlobalTheory_WCub_tri_th__d2b9dc26ad83
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_25.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullCubical_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_bb.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_eSec_pG
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj Formalism.L2.FormalSeriesBounds
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpecialFibreExt
open GlobalTheory.WCub GlobalTheory.UnifPullRig
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.SpecialFibreExt
theorem _root_.solution (U : UnifPre I D A G) (e : ℕ) :
    ∃ (L : RigLB (thickObj R I e G)) (c : CubicalStr _ L), (cubeFst I G e).IsPullCubical c U.cubG ∧
      (cubeAb (U.gt e)).IsPullCubical c D.toPre.cub := by
  obtain ⟨hL, hr, h, -⟩ := Out.CubePf.cubePull _ _ _ _ (cubeFst I G e) U.LG U.cubG
  obtain ⟨c, hc, h⟩ := (GtCubeCompare.cubical_clause_iff _ _ _ hL hr).1 h
  refine ⟨_, c, h, (isPullCubical_iff _ _ _).2 ⟨U.w e, (isGen_iff _).1 (U.w_gen e), ?_, ?_⟩⟩
  · intro Z r z p q hp hq
    have hp₀ := eSec_pG I (U.gt e)
    have hf := eSec_fstG I e G
    have m₁ : r z ∈ eSec (thickObj R I e G) ⁻¹ᵁ
        ((D.toPre.P.L.pull (U.gt e).pG.left).U (fun _ => p ⟨⟩) ⊓ (U.LG.L.pull (fstG I e G).left).U (q ⟨⟩)) :=
      ⟨mem_pull.2 (hp ⟨⟩), hq ⟨⟩⟩
    have m₂ : r z ∈ thick R I e ⁻¹ᵁ (U.LG.L.pull (eSec G)).U (q ⟨⟩) :=
      mem_pull.2 ((congrArg (fun a => a (r z) ∈ U.LG.L.U (q ⟨⟩ ⟨⟩)) hf).mp (mem_pull.1 (hq ⟨⟩)))
    have m₃ : r z ∈ thick R I e ⁻¹ᵁ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U (fun _ => p ⟨⟩) :=
      mem_pull.2 ((congrArg (fun a => a (r z) ∈ D.toPre.P.L.U (p ⟨⟩)) hp₀).mp (hp ⟨⟩))
    have W := congrArg (gm r z _) (U.w_rig e (fun _ => p ⟨⟩, q ⟨⟩) (_ ⊓ _ ⊓ _) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right)
    rw [Fintype.prod_unique, zpow_one]
    refine ((gm_res r z _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _).trans (gm_pull r _ z _ m₃ _)).symm.trans (W.symm.trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((gm_res r z _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _).trans (gm_pull r _ z _ m₁ _)) ?_)))
    exact (gm_res r z _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _).trans
      (gm_res r z _ (by exact Set.mem_iInter.2 hq) _).symm
  · refine EvenPull.pmaps_of_section (K := thK.{0}) (φ' := thφ (thickObj R I e G) (x3 _))
      (φ := thφ D.toPre.P.A (x3 _)) (ε := thε) (L' := U.LG.L.pull (fstG I e G).left) (w := U.w e)
      ((isGen_iff _).1 (U.w_gen e)) D.toPre.P.isLB hL (cubeAb (U.gt e)).F3
      (fun k => (cubeAb (U.gt e)).psum_comm k.down) c.t c.isGen D.toPre.cub.t D.toPre.cub.isGen (𝟙 _) (𝟙 _)
      (Category.id_comp _) (by simpa using Function.surjective_id) (fun y J J' hJ hJ' => ?_)
    have := (U.gt e).q_hom
    have := mono_fstG I e G
    let x := x3 (thickObj R I e G)
    have f₃ := fun k : thK.{0} => tri_thφ (thick R I e) (fstG I e G) x (𝟙 _) (Category.id_comp _).symm k
    have f₄ := fun k : thK.{0} => tri_thφ (thick R I e) (U.gt e).pG x (U.gt e).q rfl k
    let jM : thK.{0} → D.toPre.P.L.ι := fun k =>
      J (tri (thick R I e) (U.gt e).pG x ≫ thφ D.toPre.P.A (x3 D.toPre.P.A) k)
    let jL : thK.{0} → U.LG.L.ι := fun k => J' (thφ (thickObj R I e G) x k) ⟨⟩
    have mM : ∀ k, (tri (thick R I e) (U.gt e).pG x ≫ thφ D.toPre.P.A (x3 D.toPre.P.A) k) y ∈
        D.toPre.P.L.U (jM k) := fun k => hJ _
    have mL : ∀ k, (tri (thick R I e) (fstG I e G) x ≫ thφ G (x3 G) k) y ∈ U.LG.L.U (jL k) := fun k => by
      rw [f₃ k]; exact (mem_pull (F := (fstG I e G).left)).1 (hJ' (thφ (thickObj R I e G) x k))
    have e₂ := (clause_iff (tri (thick R I e) (U.gt e).pG x) (tri (thick R I e) (fstG I e G) x)
      (fun k : thK.{0} => (psum (thickObj R I e G) x k.down).left) _ _ _ (D.toPre.cub.t.s jM) (U.cubG.t.s jL)
      (fun k => (U.w e).s (fun _ => jM k, fun _ => jL k)) thε).1
      (U.w_cub e _ x jL jM (fun a b h => congrArg (fun ψ => J' ψ ⟨⟩)
        ((cancel_mono (fstG I e G).left).1 ((f₃ a).symm.trans (h.trans (f₃ b))))) (fun a b e => congrArg J e)) y
      (Set.mem_iInter.2 mM) (Set.mem_iInter.2 mL) (fun k => ⟨mem_pull.2 (by
        have := mM k; rw [f₄ k] at this; exact this), hJ' (thφ (thickObj R I e G) x k)⟩)
    simp only [Category.id_comp]
    refine e₂.trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => congrArg (· ^ thε k) ?_) ?_)
    · exact congrArg (fun a => gw (U.w e) (psum (thickObj R I e G) x k.down).left y (J a) (fun _ => jL k)) (f₄ k)
    · refine Eq.trans ?_ (val_of (L := U.LG.L.pull (fstG I e G).left) (φ := thφ (thickObj R I e G) x) (ε := thε) c.t
        (𝟙 _) y J' (fun k => J' (thφ (thickObj R I e G) x k)) (fun k => congrArg J' (Category.id_comp _))).symm
      rw [hc]
      exact (gm_rp₁ _ y _ _ _ (by exact Set.mem_iInter.2 fun k => hJ' (thφ (thickObj R I e G) x k)) _).symm
end GlobalTheory.SpecialFibreExt
