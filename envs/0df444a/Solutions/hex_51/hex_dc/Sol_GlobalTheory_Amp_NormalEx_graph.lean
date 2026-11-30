-- Prove2me | solution 1 for GlobalTheory.Amp.NormalEx.graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:44.684205+00:00
-- url     : https://prove2.me/submissions/2254a14e-e3df-4403-93da-a4fb116dfcbe

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
import Theorems.hex_26.hex_ae.Thm_GlobalTheory_Amp_NormalEx_herm_split
import Theorems.hex_ad.hex_79.Thm_GlobalTheory_Amp_NormalEx_isUnit_det
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
import Theorems.hex_44.hex_7b.Thm_GlobalTheory_Amp_Rad_herm_star
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_89.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_inv
import Theorems.hex_b9.hex_28.Thm_GlobalTheory_Amp_Rad_pEl_mem_UH
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_45.hex_01.Thm_GlobalTheory_Amp_Rad_skewM_unique
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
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
theorem _root_.solution (v : Fin r → Fin (2 * r + k + 1) → ℂ) (hiso : ∀ a b, herm (Hpk k r) (v a) (v b) = 0)
    (hs : ∀ a b, v b (esI k r a) = if a = b then 1 else 0) :
    ∃ q : PPar k r, (∀ b, pOf k r q *ᵥ v b = bvec (esI k r b)) ∧
      ∀ z, inWb k r z → (∀ b, herm (Hpk k r) z (v b) = 0) → pOf k r q *ᵥ z = z := by
  set A : Fin r → Fin (k + 1) → ℂ := fun b j => v b (wI k r j) with hA
  set S : Matrix (Fin r) (Fin r) ℂ := fun a b => v b (eI k r a) + herm (Hb k) (A b) (A a) / 2 with hS
  have hsk : Sᴴ = -S := by
    ext a b
    have h := hiso b a
    rw [herm_split] at h
    simp [hs, apply_ite (starRingEnd ℂ)] at h
    have h2 : (starRingEnd ℂ) (herm (Hb k) (A a) (A b)) = herm (Hb k) (A b) (A a) := herm_star _ _
    show star (v a (eI k r b) + herm (Hb k) (A a) (A b) / 2) = -(v b (eI k r a) + herm (Hb k) (A b) (A a) / 2)
    simp [h2]
    simp only [hA]
    linear_combination h
  obtain ⟨⟨s, t⟩, hst, -⟩ := skewM_unique (-S) (by rw [Matrix.conjTranspose_neg, hsk])
  have hp : pOf k r (-A, s, t) = pEl k r (-A) (-S) := by rw [hst]; rfl
  refine ⟨(-A, s, t), fun b => ?_, fun z hz hzv => ?_⟩
  · have h1 : pEl k r A S *ᵥ bvec (esI k r b) = v b := by
      funext x
      rw [mulVec_bvec]
      induction x using cases3
      · rw [pEl_es]; simp [hS]
      · simp [pEl_ws, hA]
      · simp [pEl_ss, hs]
    rw [hp, ← h1, Matrix.mulVec_mulVec, ← pEl_inv,
      Matrix.nonsing_inv_mul _ (isUnit_det (pEl_mem_UH A S hsk)), Matrix.one_mulVec]
  · have h1 : ∀ a, z (eI k r a) = 0 := fun a => hz _ (Or.inl a.2)
    have h2 : ∀ a, z (esI k r a) = 0 := fun a => hz _ (Or.inr (by have := a.2; simp only [esI]; omega))
    rw [hp]
    funext x
    simp only [Matrix.mulVec, dotProduct, sum3 (k := k) (r := r)]
    induction x using cases3 with
    | h1 a =>
      have h := hzv a
      rw [herm_split, herm_Hb] at h
      simp [h1, h2] at h
      simp [pEl_ew, h1, h2, hA, mul_assoc, h]
    | h2 j => simp [pEl_ww, h1, h2]
    | h3 a => simp [pEl_sw, h1, h2]
end GlobalTheory.Amp.NormalEx
