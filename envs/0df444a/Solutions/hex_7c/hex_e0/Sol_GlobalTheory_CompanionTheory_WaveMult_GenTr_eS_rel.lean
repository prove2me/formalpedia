-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.GenTr.eS_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:51:09.322816+00:00
-- url     : https://prove2.me/submissions/5c0b3ce6-2045-47f6-9b60-af74a43e669c

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
import Definitions.hex_8c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorCenterExpansion
import Theorems.hex_66.hex_f3.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_Eu_eq_Du
import Theorems.hex_ce.hex_23.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_Du_sub
import Theorems.hex_77.hex_8e.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_Du_zero
import Theorems.hex_c1.hex_2f.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_Du_bracket
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_eS_apply
import Theorems.hex_bc.hex_32.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_eS_apply_off
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_eS_eS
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.GenTr
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.GenTr
theorem _root_.solution (hR : RCalc) (s : Bool) (a b c d : Fin n) :
    (eS hR s a b : Module.End ℂ (Sm n V)) * eS hR s c d - eS hR s c d * eS hR s a b =
      (if b = c then eS hR s a d else 0) - (if a = d then eS hR s c b else 0) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  obtain ⟨u, hu, hE⟩ : ∃ u : ℂ, u * u = -1 ∧
      ∀ (p q : Fin n) (F : Mat n → V), Eu s p q F = Du u (Matrix.single p q 1) F :=
    ⟨if s then -Complex.I else Complex.I, by cases s <;> simp, fun p q F => Eu_eq_Du s p q F⟩
  by_cases hg : g ∈ GLs n
  · have h0 : ((eS hR s a b * eS hR s c d - eS hR s c d * eS hR s a b :
        Module.End ℂ (Sm n V)) f).1 g = Eu s a b (Eu s c d f.1) g - Eu s c d (Eu s a b f.1) g := by
      simp only [LinearMap.sub_apply, Module.End.mul_apply]
      exact congrArg₂ (· - ·) (eS_eS hR s a b c d f hg) (eS_eS hR s c d a b f hg)
    rw [h0]
    simp only [hE]
    rw [Du_bracket hR hu _ _ f.2.1 hg]
    have hm : (Matrix.single a b 1 * Matrix.single c d 1 - Matrix.single c d 1 * Matrix.single a b 1 : Mat n)
        = (if b = c then Matrix.single a d 1 else 0) - (if a = d then Matrix.single c b 1 else 0) := by
      congr 1
      · split_ifs with h
        · subst h; simp
        · exact Matrix.single_mul_single_of_ne _ _ _ _ h _
      · split_ifs with h
        · subst h; simp
        · exact Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _
    rw [hm, Du_sub]
    simp only [LinearMap.sub_apply]
    congr 1
    · split_ifs
      · rw [eS_apply hR s a d f hg, hE]
      · simp [Du_zero]
    · split_ifs
      · rw [eS_apply hR s c b f hg, hE]
      · simp [Du_zero]
  · have h0 : ((eS hR s a b * eS hR s c d - eS hR s c d * eS hR s a b :
        Module.End ℂ (Sm n V)) f).1 g = 0 := by
      simp only [LinearMap.sub_apply, Module.End.mul_apply]
      change (eS hR s a b (eS hR s c d f)).1 g - (eS hR s c d (eS hR s a b f)).1 g = 0
      rw [eS_apply_off hR s a b _ hg, eS_apply_off hR s c d _ hg, sub_zero]
    rw [h0]
    have h3 : ∀ (p q : Fin n), (eS hR s p q f).1 g = 0 := fun p q => eS_apply_off hR s p q f hg
    simp only [LinearMap.sub_apply]
    change 0 = ((if b = c then eS hR s a d else 0 : Module.End ℂ (Sm n V)) f).1 g - ((if a = d then eS hR s c b else 0 : Module.End ℂ (Sm n V)) f).1 g
    split_ifs <;> simp [h3]
end GlobalTheory.CompanionTheory.WaveMult.GenTr
