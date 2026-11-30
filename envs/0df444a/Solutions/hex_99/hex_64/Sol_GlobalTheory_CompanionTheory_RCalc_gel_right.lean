-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.gel_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:49:59.273458+00:00
-- url     : https://prove2.me/submissions/e107be2f-07a8-4a29-af96-2fd06152e8d8

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_2a.hex_1c.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_comp_clm
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_CompanionTheory_RCalc_DA_apply
import Theorems.hex_c4.hex_ed.Thm_GlobalTheory_CompanionTheory_RCalc_DA_smul
import Theorems.hex_26.hex_97.Thm_GlobalTheory_CompanionTheory_RCalc_preE_apply
import Theorems.hex_06.hex_92.Thm_GlobalTheory_CompanionTheory_RCalc_gel_pre
import Theorems.hex_8b.hex_a1.Thm_GlobalTheory_CompanionTheory_RCalc_mapsTo_mulR
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_76.hex_3b.Thm_GlobalTheory_CompanionTheory_RCalc_trPw_conj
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (s : Bool) (m : ℕ) {x : Mat n} (hx : x ∈ GLs n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n))
    {g : Mat n} (hg : g ∈ GLs n) : gel s m (fun y => f (y * x)) g = gel s m f (g * x) := by
  have hu : IsUnit x.det := isUnit_iff_ne_zero.mpr hx
  have hyx : x⁻¹ * x = 1 := Matrix.nonsing_inv_mul x hu
  have hxy : x * x⁻¹ = 1 := Matrix.mul_nonsing_inv x hu
  refine gel_pre (mulR x) (mapsTo_mulR hx) s m ?_ hf hg
  refine Commute.symm (trPw_conj (fun r X => DA_smul r X) s m hyx fun X => ?_)
  ext h : 1
  refine Sm_ext fun y hy => ?_
  show (DA n V X (preE (mulR x) (mapsTo_mulR hx) h)).1 y = (preE (mulR x) (mapsTo_mulR hx) (DA n V (x⁻¹ * X * x) h)).1 y
  rw [preE_apply _ _ _ hy, DA_apply _ _ (mapsTo_mulR hx hy), DA_apply _ _ hy,
    Rd_congr X (fun _ h' => preE_apply (mulR x) (mapsTo_mulR hx) h h') hy]
  have := fderiv_comp_clm (mulR x) (differentiableAt_of_smooth h.2.1 (mapsTo_mulR hx hy)) (y * X)
  refine this.trans ?_
  have e : y * x * (x⁻¹ * X * x) = y * X * x := by
    calc y * x * (x⁻¹ * X * x) = y * (x * x⁻¹) * X * x := by simp only [mul_assoc]
      _ = y * X * x := by rw [hxy, mul_one]
  simp only [Rd, mulR_apply, e]
  rfl
end GlobalTheory.CompanionTheory.RCalc
