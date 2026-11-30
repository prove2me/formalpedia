-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SizeMove.norm_det_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:36.877044+00:00
-- url     : https://prove2.me/submissions/2e6efb89-32d1-49f3-9c27-3ea9f9d73873

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_1e.Thm_GlobalTheory_Count_Test_embedding_cases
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable (I : AutInst)
namespace GlobalTheory.FlagMeas.SizeMove
theorem _root_.solution (x : I.GA) (w : InfinitePlace I.E) {r : ℕ} (e : Fin r → Fin I.n → I.E) :
    (Formalism.HN.gramPl (bas I) (frm I x) w e).det.re =
      ‖(Matrix.of fun a b =>
        star ((uMat (x.1 (w.comap (algebraMap I.F I.E))))⁻¹ *ᵥ crd I (w.comap (algebraMap I.F I.E)) (e a)) ⬝ᵥ
          ((uMat (x.1 (w.comap (algebraMap I.F I.E))))⁻¹ *ᵥ crd I (w.comap (algebraMap I.F I.E)) (e b))).det‖ := by
  set v := w.comap (algebraMap I.F I.E) with hv
  set U := uMat (x.1 v) with hU
  set G : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b =>
    star (U⁻¹ *ᵥ crd I v (e a)) ⬝ᵥ (U⁻¹ *ᵥ crd I v (e b)) with hG
  have hre : G.det.re = ‖G.det‖ := by
   open ComplexOrder in
   · have hpsd : G.PosSemidef := by
       have hGC : G = (Matrix.of fun i a => (U⁻¹ *ᵥ crd I v (e a)) i)ᴴ *
           (Matrix.of fun i a => (U⁻¹ *ᵥ crd I v (e a)) i) := by
         ext a b
         simp [hG, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply]
       rw [hGC]
       exact Matrix.posSemidef_conjTranspose_mul_self _
     have h := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => hpsd.eigenvalues_nonneg i
     obtain ⟨t, ht0, htz⟩ : ∃ t : ℝ, 0 ≤ t ∧ G.det = (t : ℂ) :=
       ⟨∏ i, hpsd.1.eigenvalues i, h, by rw [hpsd.1.det_eq_prod_eigenvalues]; simp⟩
     rw [htz, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg ht0]
  rw [← hre]
  have hvec : ∀ y : Fin I.n → I.E, Formalism.HermitianLatticesTheory.vecAt (bas I) w y = fun i => w.embedding (y i) := by
    intro y; ext i; simp [Formalism.HermitianLatticesTheory.vecAt]
  by_cases hw : w.embedding = I.φ v
  · have hfr : frm I x w = I.P v * U := by
      simp only [frm, hU, hv]; rw [if_pos hw]
    have hf : ∀ y, Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I x) w y = U⁻¹ *ᵥ crd I v y := by
      intro y
      rw [Formalism.HermitianLatticesTheory.fcoord, hfr, hvec, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, crd, hw]
    congr 2
    ext a b
    simp [Formalism.HN.gramPl, Formalism.HermitianLatticesTheory.majAt, hf, hG, dotProduct]
  · have hw2 : w.embedding = ComplexEmbedding.conjugate (I.φ v) :=
      (GlobalTheory.Count.Test.embedding_cases I w).resolve_left hw
    have hfr : frm I x w = (I.P v * U).map (starRingEnd ℂ) := by
      simp only [frm, hU, hv]; rw [if_neg hw]
    have hmap : ∀ A : Matrix (Fin I.n) (Fin I.n) ℂ, A.map (starRingEnd ℂ) = Aᴴᵀ := by
      intro A; ext i j; simp [Matrix.conjTranspose_apply]
    have hinv : ((I.P v * U).map (starRingEnd ℂ))⁻¹ = ((I.P v * U)⁻¹).map (starRingEnd ℂ) := by
      rw [hmap, hmap, ← Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv]
    have hf : ∀ y, Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I x) w y =
        fun i => starRingEnd ℂ ((U⁻¹ *ᵥ crd I v y) i) := by
      intro y
      ext i
      rw [Formalism.HermitianLatticesTheory.fcoord, hfr, hinv, hvec, crd, Matrix.mulVec_mulVec, ← Matrix.mul_inv_rev,
        RingHom.map_mulVec]
      congr 1
      ext l
      simp [hw2, ComplexEmbedding.conjugate_coe_eq]
    have hgr : Formalism.HN.gramPl (bas I) (frm I x) w e = G.map (starRingEnd ℂ) := by
      ext a b
      simp [Formalism.HN.gramPl, Formalism.HermitianLatticesTheory.majAt, hf, hG, dotProduct, map_sum]
    have hc := RingHom.map_det (starRingEnd ℂ) G
    rw [RingHom.mapMatrix_apply] at hc
    rw [hgr, ← hc]
    simp
end GlobalTheory.FlagMeas.SizeMove
