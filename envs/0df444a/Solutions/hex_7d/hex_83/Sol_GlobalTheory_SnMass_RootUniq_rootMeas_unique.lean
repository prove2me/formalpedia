-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.rootMeas_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:32.295324+00:00
-- url     : https://prove2.me/submissions/a7c30a4a-3cec-4c98-92e6-16602cdbc3bf

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_f8.hex_6b.Thm_GlobalTheory_SnMass_RootUniq_map_lr
import Theorems.hex_93.hex_0d.Thm_GlobalTheory_SnMass_RootUniq_pt_move
import Theorems.hex_57.hex_5a.Thm_P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_SnMass_RootUniq_conc_conj
import Theorems.hex_5e.hex_53.Thm_GlobalTheory_SnMass_RootUniq_conc_lmul
import Theorems.hex_7f.hex_55.Thm_GlobalTheory_SnMass_RootUniq_map_lr_lr
import Theorems.hex_16.hex_a0.Thm_GlobalTheory_SnMass_RootUniq_lmul_eq
import Theorems.hex_27.hex_f6.Thm_GlobalTheory_SnMass_RootUniq_lr_one
import Theorems.hex_9b.hex_65.Thm_GlobalTheory_SnMass_RootUniq_uniq
import Theorems.hex_3f.hex_13.Thm_GlobalTheory_SnMass_RootUniq_good_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_Amp_RootMove_continuous_lr
import Theorems.hex_40.hex_04.Thm_GlobalTheory_Amp_RootMove_measurable_rootCoords
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_Amp_RootMove_unit_det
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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (γ : Mat D.R.k D.R.rS) (p p' : Point ℂ (D.R.rS + 1)) (μ μ' : Measure (Mt D.R.k D.R.rS)), inWb D.R.k D.R.rS z → inWb D.R.k D.R.rS z' → 0 < Tz D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z' → γ ∈ GG D.R.k D.R.rS → Gf D.R.k D.R.rS z z' γ ≠ 0 → 0 < D.host.ka → Formalism.MainNotions.S.IsRootMeasR D z z' p γ μ → Formalism.MainNotions.S.IsRootMeasR D z z' p' γ μ' → p = p' ∧ μ = μ' ∧ IsHaarOn (Rset D.R.k D.R.rS γ) μ := by
  intro D z z' γ p p' μ μ' hz hz' _ _ hγ hG hka hR hR'
  obtain ⟨m, hm, m', hm', g₁, e₁, hZ₁, μ₁, k0, k1, rfl⟩ := hR'
  obtain ⟨n, hn, n', hn', g₀, e₀, hZ₀, μ₀, h0, h1, rfl⟩ := hR
  have N := nSubgroup D.R.k D.R.rS
  obtain ⟨hg₁, hG₁⟩ := good_of hz hz' hm hm' (e₁ ▸ hγ) (e₁ ▸ hG)
  subst e₀
  obtain ⟨hg₀, hG₀⟩ := good_of hz hz' hn hn' hγ hG
  have um := unit_det hm.1
  have um' := unit_det hm'.1
  have un := unit_det hn.1
  have un' := unit_det hn'.1
  have ha := N.2.1 _ (N.2.2 _ hm) _ hn
  have hb := N.2.1 _ hn' _ (N.2.2 _ hm')
  have e : m⁻¹ * n * g₀ * (n' * m'⁻¹) = g₁ := by
    have : m⁻¹ * n * g₀ * (n' * m'⁻¹) = m⁻¹ * (n * g₀ * n') * m'⁻¹ := by simp only [Matrix.mul_assoc]
    rw [this, e₁, Matrix.mul_assoc m, Matrix.nonsing_inv_mul_cancel_left _ _ um,
      Matrix.mul_nonsing_inv_cancel_right _ _ um']
  obtain rfl : p = p' := (pt_move hz hz' ha hb hZ₀ (e.symm ▸ hZ₁)).1
  change _ ∧ μ₀.map (lr n'⁻¹ n') = μ₁.map (lr m'⁻¹ m') ∧ IsHaarOn _ (μ₀.map (lr n'⁻¹ n'))
  have back : (μ₀.map (lr n'⁻¹ n')).map (lr n' n'⁻¹) = μ₀ := by
    rw [map_lr_lr, Matrix.mul_nonsing_inv _ un', lr_one, Measure.map_id]
  refine ⟨rfl, ?_, ?_, ?_, conc_conj hn' hn h0, fun s hs => ?_⟩
  · have := uniq hz hz' hg₁ hG₁ hZ₁ (e ▸ conc_conj hb ha h0) k0
      ((map_lr hz' p (N.2.2 _ hb) hb h0 h1).trans k1.symm)
    rw [← this, map_lr_lr, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ um',
      Matrix.nonsing_inv_mul_cancel_left _ _ um', Matrix.nonsing_inv_mul_cancel_right _ _ um']
  · refine SigmaFinite.of_map _ (continuous_lr n' n'⁻¹).measurable.aemeasurable ?_
    rw [back]
    refine SigmaFinite.of_map _ (measurable_rootCoords z' p).aemeasurable ?_
    rw [h1]
    exact inferInstanceAs (SigmaFinite (Real.toNNReal _ • volume))
  · intro h
    rw [h, Measure.map_zero] at back
    rw [← back, Measure.map_zero] at h1
    have hg : 0 < gg D := mul_pos (by exact_mod_cast (D.host.g_prime 0).pos) (by exact_mod_cast (D.host.g_prime 1).pos)
    have := Real.pi_pos
    have h2 := congrArg (fun ν : Measure (rootPat p → ℂ) => ν Set.univ) h1
    simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply] at h2
    rcases mul_eq_zero.1 h2.symm with h2 | h2
    · exact absurd h2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · exact NeZero.ne _ (Measure.measure_univ_eq_zero.1 h2)
  · have hs' : n' * s * n'⁻¹ ∈ Rset _ _ g₀ := by
      have := conj_mem' (N.2.2 _ hn') (N.2.2 _ hn) hs
      rwa [Matrix.nonsing_inv_nonsing_inv _ un', Matrix.mul_assoc n, Matrix.nonsing_inv_mul_cancel_left _ _ un,
        Matrix.mul_nonsing_inv_cancel_right _ _ un'] at this
    have hinv : μ₀.map (lr (n' * s * n'⁻¹) 1) = μ₀ := by
      refine uniq hz hz' hg₀ hG₀ hZ₀ ?_ h0 ((map_lr hz' p hs'.1 N.1 h0 h1).trans h1.symm)
      exact conc_lmul hg₀ hs' h0
    conv_rhs => rw [← hinv]
    rw [lmul_eq, map_lr_lr, map_lr_lr, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc n',
      Matrix.nonsing_inv_mul_cancel_left _ _ un']
end GlobalTheory.SnMass.RootUniq
