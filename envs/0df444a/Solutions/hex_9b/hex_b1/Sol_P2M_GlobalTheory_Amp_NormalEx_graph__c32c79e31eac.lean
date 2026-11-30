-- Prove2me | solution 1 for P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:22:01.023297+00:00
-- url     : https://prove2.me/submissions/40cecf29-ebfc-4b0a-8a46-c8bb4e390c79

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
import Theorems.hex_51.hex_dc.Thm_GlobalTheory_Amp_NormalEx_graph
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormalEx
theorem _root_.solution (u : Fin r → Fin (2 * r + k + 1) → ℂ) (hiso : ∀ a b, herm (Hpk k r) (u a) (u b) = 0)
    (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : Z.det ≠ 0) (hs : ∀ a b, u b (esI k r a) = Z a b) :
    ∃ q : PPar k r, (∀ b, pOf k r q *ᵥ u b ∈ Xst k r) ∧
      ∀ z, inWb k r z → (∀ b, herm (Hpk k r) z (u b) = 0) → pOf k r q *ᵥ z = z := by
  have hu : IsUnit Z.det := isUnit_iff_ne_zero.2 hZ
  have hr : ∀ (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ), (∀ b, herm (Hpk k r) z (u b) = 0) →
      herm (Hpk k r) z (∑ b, c b • u b) = 0 := fun z c h => by
    unfold herm at h ⊢
    simp [star_sum, star_smul, sum_dotProduct, h]
  have hl : ∀ (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ), (∀ b, herm (Hpk k r) (u b) z = 0) →
      herm (Hpk k r) (∑ b, c b • u b) z = 0 := fun z c h => by
    unfold herm at h ⊢
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, h]
  obtain ⟨q, h1, h2⟩ := graph (k := k) (fun c => ∑ b, Z⁻¹ b c • u b)
    (fun a b => hl _ _ fun c => hr _ _ fun d => hiso c d) (fun a b => by
      have := congrFun (congrFun (Matrix.mul_nonsing_inv Z hu) a) b
      simpa [Matrix.mul_apply, Matrix.one_apply, hs, mul_comm] using this)
  refine ⟨q, fun b => ?_, fun z hz hzu => h2 z hz fun b => hr _ _ hzu⟩
  have : u b = ∑ c, Z c b • ∑ d, Z⁻¹ d c • u d := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have e : ∀ d, ∑ c, Z c b * Z⁻¹ d c = if d = b then 1 else 0 := fun d => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul Z hu) d) b
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
    simp [e]
  rw [this, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [Matrix.mulVec_smul, h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
end GlobalTheory.Amp.NormalEx
