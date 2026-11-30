-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.tanLin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:57.399129+00:00
-- url     : https://prove2.me/submissions/3032f311-90a7-4c42-a91b-54670a1ebbff

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_62.hex_af.Thm_GlobalTheory_ReframeClauses_epi_dualMap
import Theorems.hex_8f.hex_77.Thm_GlobalTheory_ReframeClauses_isCombAt_bc
import Theorems.hex_5b.hex_2f.Thm_GlobalTheory_ReframeClauses_isTanAt_of_isCombAt
import Theorems.hex_ae.hex_5e.Thm_GlobalTheory_ReframeClauses_isEigAt_of_isCombAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_39.hex_f7.Thm_Formalism_L2_PjFree_isCombAt_exists
import Theorems.hex_61.hex_68.Thm_Formalism_L2_PjFree_isCombAt_single
import Theorems.hex_ee.hex_e6.Thm_Formalism_L2_PjFree_isCombAt_unique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
namespace GlobalTheory.ReframeClauses
theorem _root_.solution : TanLin Xo ↔ CombLinearAt Xo c := by
  constructor
  · intro h S _ _ x m v hv
    refine ⟨fun cf => ?_, fun cf w hw => isTanAt_of_isCombAt hv hw,
      fun τ he cf w hw => isEigAt_of_isCombAt hv he hw, Formalism.L2.PjFree.isCombAt_single hv,
      fun n M w hw b z hz => ?_⟩
    · obtain ⟨w, hw⟩ := Formalism.L2.PjFree.isCombAt_exists hv cf
      exact ⟨w, hw, fun w' hw' => Formalism.L2.PjFree.isCombAt_unique hw' hw⟩
    · have := h S x v hv w (Matrix.of fun j i => M i j) b z hw hz
      convert this using 1
      funext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
  · intro h S _ x m v hv m' w A N w' hw hw'
    let _ : Algebra ℚ S := ((Spec.preimage (x ≫ Xo.s)).hom.comp (algebraMap ℚ (KA l))).toAlgebra
    let _ : Algebra c.F (S ⊗[ℚ] c.F) := Algebra.TensorProduct.rightAlgebra
    let φ : S →+* S ⊗[ℚ] c.F := algebraMap _ _
    have : Epi (spMap (dualMap φ)) := epi_dualMap (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
    obtain ⟨w₀, hw₀⟩ := Formalism.L2.PjFree.isCombAt_exists hv (A.mulVec N)
    have h1 := (h (S ⊗[ℚ] c.F) (spMap φ ≫ x) m _ (fun j => ReciprocityTheory.ChartRestriction.G.PullbackSections.tan_bc φ (hv j))).2.2.2.2 m'
      (fun i j => φ (A j i)) _ (fun i => isCombAt_bc φ (hw i)) _ _ (isCombAt_bc φ hw')
    have h2 := isCombAt_bc φ hw₀
    have e : (fun j => φ (A.mulVec N j)) = fun j => ∑ i, φ (N i) * φ (A j i) := by
      funext j
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [e] at h2
    rw [(cancel_epi _).1 (Formalism.L2.PjFree.isCombAt_unique h1 h2)]
    exact hw₀
end GlobalTheory.ReframeClauses
