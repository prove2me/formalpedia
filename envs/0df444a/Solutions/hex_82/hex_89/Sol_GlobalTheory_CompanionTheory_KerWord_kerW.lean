-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerWord.kerW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:57.031528+00:00
-- url     : https://prove2.me/submissions/b16b288d-2214-4d5e-9f5a-5410081f823c

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_af.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelWeightFacts
import Theorems.hex_ba.hex_9f.Thm_GlobalTheory_CompanionTheory_KerWord_inv_inv_mat
import Theorems.hex_20.hex_e8.Thm_GlobalTheory_CompanionTheory_KerWord_zOp_post
import Theorems.hex_cf.hex_bb.Thm_GlobalTheory_CompanionTheory_KerWord_zOp_trans
import Theorems.hex_59.hex_d8.Thm_GlobalTheory_CompanionTheory_KerWord_act_eq_Lk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_e6.hex_97.Thm_GlobalTheory_CompanionTheory_RCalc_gel_left
import Theorems.hex_76.hex_af.Thm_GlobalTheory_CompanionTheory_RCalc_gel_post
import Theorems.hex_99.hex_64.Thm_GlobalTheory_CompanionTheory_RCalc_gel_right
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_8b.hex_a1.Thm_GlobalTheory_CompanionTheory_RCalc_mapsTo_mulR
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_fe.hex_ea.Thm_GlobalTheory_CompanionTheory_RCalc_unitary_mem_GLs
import Theorems.hex_b0.hex_7c.Thm_GlobalTheory_CompanionTheory_WaveWords_good_gel
import Theorems.hex_94.hex_36.Thm_GlobalTheory_CompanionTheory_WaveWords_good_zOp
import Theorems.hex_35.hex_77.Thm_GlobalTheory_CompanionTheory_WaveWords_isOpen_GLs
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
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerWord
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.RCalc (isOpen_GLs mulL mulR Rd_congr Rd_contDiffOn mapsTo_mulR gel_left gel_right gel_post)
open GlobalTheory.CompanionTheory.WaveWords (good_gel good_zOp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KerWord
theorem _root_.solution : KerW := by
  rintro n _ _ μ _ E w g hL hU hR ⟨k₀, hs, ⟨R, hR0⟩, heq, hact⟩
  haveI := FiniteDimensional.complete ℂ E.V
  have hKs : ContDiffOn ℝ ∞ (fun y : Mat n => k₀ y⁻¹) (GLs n) :=
    hs.comp GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv fun _ hy => inv_mem hy
  have hKc : Cpt (fun y : Mat n => k₀ y⁻¹) :=
    ⟨R, fun y hy h => hR0 _ (inv_mem hy) (by rwa [(hL n).2.1 y hy])⟩
  have hZs := (good_zOp hR w).1 _ hKs
  have hZc : Cpt (zOp w fun y : Mat n => k₀ y⁻¹) :=
    (Rel.zOp (μ := μ) hL (f := 0) continuousOn_const (B := Lk μ (fun y => k₀ y⁻¹) 0)
      ⟨hKs, hKc, fun _ _ => rfl⟩ w).2.1
  refine ⟨fun y => zOp w (fun y : Mat n => k₀ y⁻¹) y⁻¹, hZs.comp GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv fun _ hy => inv_mem hy,
    ?_, ?_, ?_⟩
  · obtain ⟨R', hR'⟩ := hZc
    exact ⟨R', fun y hy h => hR' _ (inv_mem hy) (by rwa [(hL n).2.1 y hy])⟩
  · intro y hy k₁ k₂
    have hk₁ := GlobalTheory.CompanionTheory.RCalc.unitary_mem_GLs k₁
    have hk₂ := GlobalTheory.CompanionTheory.RCalc.unitary_mem_GLs k₂
    have hinv : ∀ x : Mat n, (k₁.1 * x * k₂.1)⁻¹ = k₂.1⁻¹ * x⁻¹ * k₁.1⁻¹ := fun x => by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have hinv' : ∀ x : Mat n, (k₂.1⁻¹ * x * k₁.1⁻¹)⁻¹ = k₁.1 * x⁻¹ * k₂.1 := fun x => by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_mat hk₁, inv_inv_mat hk₂, Matrix.mul_assoc]
    let L : (E.V →L[ℂ] E.V) →L[ℂ] (E.V →L[ℂ] E.V) :=
      (ContinuousLinearMap.mul ℂ (E.V →L[ℂ] E.V) (E.ρ k₁)).comp
        ((ContinuousLinearMap.mul ℂ (E.V →L[ℂ] E.V)).flip (E.ρ k₂))
    have hLa : ∀ T, L T = E.ρ k₁ * T * E.ρ k₂ := fun T => by
      simp [L, mul_assoc]
    have hE : Set.EqOn (fun x : Mat n => k₀ (k₂.1⁻¹ * x * k₁.1⁻¹)⁻¹) (fun x => L (k₀ x⁻¹)) (GLs n) := fun x hx => by
      show k₀ (k₂.1⁻¹ * x * k₁.1⁻¹)⁻¹ = L (k₀ x⁻¹)
      rw [hinv', hLa, heq _ (inv_mem hx)]
    show zOp w (fun y : Mat n => k₀ y⁻¹) (k₁.1 * y * k₂.1)⁻¹ = _
    rw [hinv y, ← zOp_trans hR (inv_mem hk₂) (inv_mem hk₁) w hKs (inv_mem hy),
      (good_zOp hR w).2.2 _ _ hE (inv_mem hy), zOp_post hR L w hKs (inv_mem hy), hLa]
  · intro u hu x hx
    have hf : ContinuousOn (u 0) (GLs n) := (hu.2.1 0).1.continuousOn
    have h0 : Rel μ (u 0) (fun y : Mat n => k₀ y⁻¹) (fun x' => ∫ t, (g t : ℂ) • u t x') :=
      ⟨hKs, hKc, fun x hx => (hact u hu x hx).symm.trans (act_eq_Lk μ E k₀ (u 0) hx)⟩
    have h1 := (h0.zOp hL hf w).2.2 x hx
    rw [h1, act_eq_Lk μ E _ (u 0) hx]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [inv_inv_mat (mul_mem (val_mem z⁻¹) hx)]
end GlobalTheory.CompanionTheory.KerWord
