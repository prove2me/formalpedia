-- Prove2me | solution 2 for GlobalTheory.CoverPoint.exists_ext_lift_to_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:09.761243+00:00
-- url     : https://prove2.me/submissions/81f6b0f9-07c9-401d-8ed1-e6963950be7e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralFramedPointBaseChangeCdvrTransitivStatement
import Definitions.hex_0b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfFramedPointOverIntegralStatement
import Definitions.hex_3f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtensionIntegralFramedPointLiftCove
import Theorems.hex_c9.hex_41.Thm_GlobalTheory_CoverPoint_exists_finite_subfield
import Theorems.hex_0f.hex_e9.Thm_P2M_GlobalTheory_CoverPoint_spMap_comp__43c7cc283e27
import Theorems.hex_55.hex_d0.Thm_GlobalTheory_CoverPoint_epi_spMap
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_PlaceExtField_exists_cdvr_finite_extension
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ad.hex_1a.Thm_GlobalTheory_T_exists_integralFramedPoint_baseChange_cdvr_transitive
import Theorems.hex_7f.hex_9a.Thm_GlobalTheory_T_integral_of_framed_point_over_integral
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_56.hex_45.Thm_GlobalTheory_frames_lift_to_cover
import Theorems.hex_98.hex_3a.Thm_P2M_GlobalTheory_ArcBaseChange_spMap_comp__a94d35b87423
import Theorems.hex_9e.hex_b7.Thm_P2M_GlobalTheory_ArcQ_FrBC_spMap_comp__8e7780417328
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.CoverPoint
namespace GlobalTheory.CoverPoint
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), d.IsLev → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), T.FinRes → ∃ (T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ) (y' : IntFr Xo c T' (iT.comp io)) (io₂ : d.c₂.F →+* T'.Fr) (y₂ : IntFr d.Xo₂ d.c₂ T' io₂), IsExt y iT e y' ∧ T'.FinRes ∧ (∀ a : c.F, io₂ (d.eF a) = iT (io a)) ∧ (letI := (iT.comp io).toAlgebra; letI := io₂.toAlgebra; FrOver d y₂.1 y'.1) := by
  intro E _ _ _ H Dw l Xo c n d hd T io y hT
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  let j : d.c₂.F →+* c.F := d.eF.symm.toAlgHom.toRingHom
  have hj : ∀ a : c.F, j (d.eF a) = a := fun a => d.eF.symm_apply_apply a
  let k := AlgebraicClosure T.Fr
  have key : ∃ p : Sp k ⟶ d.Xo₂.X, p ≫ d.r = spMap (algebraMap T.Fr k) ≫ xOf y ∧
      p ≫ d.Xo₂.s = spMap ((algebraMap T.Fr k).comp
        ((io.comp j).comp (IntermediateField.inclusion d.c₂.le).toRingHom)) := by
    letI := io.toAlgebra
    letI : Algebra c.F k := ((algebraMap T.Fr k).comp io).toAlgebra
    letI : Algebra d.c₂.F k := ((algebraMap T.Fr k).comp (io.comp j)).toAlgebra
    let ψ : T.Fr →ₐ[c.F] k := { algebraMap T.Fr k with commutes' := fun _ => rfl }
    obtain ⟨z, hz⟩ := GlobalTheory.FramedBaseChange.exists_frMap hL E H Dw l Xo c T.Fr k ψ y.1
    obtain ⟨z₂, hz₂⟩ := hd.2.2.2.2.2.2.1 k (fun a => by
      change algebraMap T.Fr k (io (j (d.eF a))) = algebraMap T.Fr k (io a)
      rw [hj]) z
    exact ⟨z₂.x, hz₂.1.trans hz.1, z₂.x_over⟩
  obtain ⟨p, hp1, hp2⟩ := key
  haveI := d.Xo₂.smooth
  haveI : Smooth d.Xo₂.s := SmoothOfRelativeDimension.smooth Dw.dim _
  obtain ⟨K, hK, q, hq⟩ := exists_finite_subfield d.Xo₂.s _ p hp2
  haveI := epi_spMap (algebraMap K k)
  have hKk : (algebraMap K k).comp (algebraMap T.Fr K) = algebraMap T.Fr k := rfl
  have hq1 : q ≫ d.r = spMap (algebraMap T.Fr K) ≫ xOf y := by
    rw [← cancel_epi (spMap (algebraMap K k)), ← Category.assoc, hq, hp1, ← Category.assoc, spMap_comp', hKk]
  have hq2 : q ≫ d.Xo₂.s = spMap ((algebraMap T.Fr K).comp
      ((io.comp j).comp (IntermediateField.inclusion d.c₂.le).toRingHom)) := by
    rw [← cancel_epi (spMap (algebraMap K k)), ← Category.assoc, hq, hp2, spMap_comp']
    rfl
  obtain ⟨T', iT, e, ψ, φ, he, hv, hψ, -, hfin⟩ := GlobalTheory.PlaceExtField.exists_cdvr_finite_extension T K
  have hψ' : ψ.toRingHom.comp (algebraMap T.Fr K) = iT := RingHom.ext hψ
  obtain ⟨⟨y', hy'⟩, hx⟩ := GlobalTheory.T.exists_integralFramedPoint_baseChange_cdvr_transitive E H Dw l Xo c T T' io y iT e he hv
  have hx' := (hx y' hy').1
  let io₂ : d.c₂.F →+* T'.Fr := iT.comp (io.comp j)
  have hio : ∀ a : c.F, io₂ (d.eF a) = iT (io a) := fun a => by
    change iT (io (j (d.eF a))) = _
    rw [hj]
  letI := (iT.comp io).toAlgebra
  letI := io₂.toAlgebra
  obtain ⟨y₂, -, hy₂⟩ := (GlobalTheory.frames_lift_to_cover hL E H Dw l Xo c n d).1 T'.Fr hio y'.1
    (spMap ψ.toRingHom ≫ q)
    (by rw [Category.assoc, hq1, ← Category.assoc, spMap_comp', hψ']; exact hx'.symm)
    (by rw [Category.assoc, hq2, spMap_comp', ← RingHom.comp_assoc, hψ']; rfl)
  exact ⟨T', iT, e, y', io₂, ⟨y₂, GlobalTheory.Frames.allTest_of_secBaseChange hL.secBaseChange E H Dw d.l₂ d.Xo₂ d.c₂ _ y₂,
    GlobalTheory.T.integral_of_framed_point_over_integral E H Dw l Xo c n d T' (iT.comp io) io₂ y' hio y₂ hy₂⟩, hy', hfin hT, hio, hy₂⟩
end GlobalTheory.CoverPoint
