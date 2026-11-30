-- Prove2me | solution 1 for GlobalTheory.NearCount.mem_lowSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:12.231876+00:00
-- url     : https://prove2.me/submissions/b2ab2dae-ad8f-42ee-ae04-22dc6e0688ad

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSubspaces
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRealSubmoduleBlockFinrankLe
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubmoduleSkewBlockFinrankLe
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoweringDifferenceOfIsometries
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerAddInnerEqZeroSpan
import Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
import Theorems.hex_cc.hex_d4.Thm_GlobalTheory_NearCount_norm_opM_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_01.hex_af.Thm_GlobalTheory_CountSteps_steps
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_59.hex_a0.Thm_GlobalTheory_NearLower_near_lowers_steps
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_PointEquivariance_equivariance
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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



set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.NearCount
theorem _root_.solution (de : ℝ) (hde : 0 < de) (hde' : de < 1 / 4) (a : ℕ)
    (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (t : ℕ → ℝ) (ht : ∀ p, 0 < t p) (hta : t a = 2)
    (hLe : ∀ p ≤ 2 * a, G (p + 1) = stepLe I x (t p))
    (hLt : ∀ p ≤ 2 * a, G p = stepLt I x (if p = a then 1 / 2 else t p))
    (g : I.GA) (hg : g ∈ nearSet I x de) (γ : GL (Fin I.n) I.E)
    (h1 : γ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J)
    (h2 : ∀ v, uMat (g.1 v) = (I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
    (h3 : I.fmat g.2 = (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F))) :
    (γ : Matrix (Fin I.n) (Fin I.n) I.E) ∈ lowSet I x a G de := by
  refine ⟨h1, fun p hp y hy => ?_, fun w => ?_⟩
  · have hl := (GlobalTheory.NearLower.near_lowers_steps I x de hde hde').1 γ g h1 h2 h3 hg (t p) (ht p)
    rw [hLe p hp] at hy
    have hm : ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - 1) *ᵥ y ∈ stepLe I x (de * t p) :=
      hl ⟨y, hy, Matrix.toLin'_apply _ _⟩
    rw [hLt p hp]
    refine (GlobalTheory.CountSteps.steps I x _ (mul_pos hde (ht p))).2.2.2.1 _ ?_ hm
    split_ifs with h
    · rw [h, hta]; linarith
    · nlinarith [ht p]
  · have he : (frm I x w)⁻¹ * ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - 1).map w.embedding * frm I x w =
        (frm I x w)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map w.embedding * frm I x w - 1 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ (FrameMajorant.frm_unit I x w)]
    have hn := hg.2.2 (w.comap (algebraMap I.F I.E))
    rw [op, he]
    refine (norm_opM_le _).trans (le_trans (le_of_eq ?_) hn)
    rcases (GlobalTheory.PointEquivariance.equivariance I x γ g h1 h2 h3).2.2.2.2.2.2 w with h | h
    · rw [h]
    · rw [h]
      congr 1
      unfold hs
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.norm_conj]
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, Complex.conj_conj, Matrix.one_apply]
      split_ifs <;> simp
end GlobalTheory.NearCount
