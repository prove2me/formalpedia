-- Prove2me | solution 1 for GlobalTheory.DecGapBound.dec_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:10.733977+00:00
-- url     : https://prove2.me/submissions/94643a72-cac9-4333-9586-70554c8f6e50

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula
import Theorems.hex_48.hex_bb.Thm_GlobalTheory_DecGapBound_norm_Phi_le
import Theorems.hex_6b.hex_52.Thm_P2M_GlobalTheory_DecGapBound_Phi_one__523992d8c204
import Theorems.hex_41.hex_51.Thm_GlobalTheory_DecGapBound_continuous_toMK
import Theorems.hex_b0.hex_ff.Thm_GlobalTheory_DecGapBound_weighted_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_e8.Thm_GlobalTheory_LowKProj_lowK_projection
import Theorems.hex_fc.hex_47.Thm_GlobalTheory_LowKProj_mem_UJset_of_Kset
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound
namespace GlobalTheory.DecGapBound
theorem _root_.solution (hF : FormulaGap) (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hlam : IsHCParam lam) (hDS : IsDS ε lam σ)
    (h : ℝ) (hgap : GapAtLeast ε lam h)
    (hh : 120 * (n : ℝ) * ((rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : inP ε X) (u : H) (hu : u ∈ lowKSub ε lam σ)
    (v : H) (hv : v ∈ lowKSub ε lam σ) :
    ‖⟪v, σ (NormedSpace.exp X) u⟫_ℂ‖ ≤ decHS h (rkR ε) (Real.sqrt (hs X)) * ‖u‖ * ‖v‖ := by
  haveI : CompleteSpace H := hDS.1
  obtain ⟨w, hw⟩ := (GlobalTheory.LowKProj.lowK_projection n ε lam H σ hDS).1
  have hURep := hDS.2.2.1
  have hform := hF n ε lam H σ hlam hDS h hgap hh w hw
  have hK : ∀ k : KG ε, toMK k ∈ Kset ε := fun k => k.2
  have hUJ : ∀ k : KG ε, toMK k ∈ UJset ε := fun k => GlobalTheory.LowKProj.mem_UJset_of_Kset (hK k)
  have hinv : ∀ k : KG ε, (toMK k)⁻¹ * toMK k = 1 := fun k =>
    Matrix.nonsing_inv_mul _
      (Matrix.isUnit_det_of_left_inverse ((Matrix.mem_unitaryGroup_iff').1 (hK k).1))
  have hcont : ∀ x : H, Continuous (fun k : KG ε => σ (toMK k) x) := fun x =>
    (hURep.2.2 x).comp_continuous (continuous_toMK ε) hUJ
  have hnorm : ∀ (k : KG ε) (x : H), ‖σ (toMK k) x‖ = ‖x‖ := fun k x => hURep.2.1 _ (hUJ k) x

  have hint : ∀ x : H, Integrable (fun k : KG ε => ‖⟪x, σ (toMK k) w⟫_ℂ‖ ^ 2) (muK ε) := by
    intro x
    refine Integrable.of_bound ((continuous_const.inner (hcont w)).norm.pow 2).aestronglyMeasurable
      (‖x‖ ^ 2) (Filter.Eventually.of_forall fun k => ?_)
    have h1 : ‖⟪x, σ (toMK k) w⟫_ℂ‖ ≤ ‖x‖ := by
      calc ‖⟪x, σ (toMK k) w⟫_ℂ‖ ≤ ‖x‖ * ‖σ (toMK k) w‖ := norm_inner_le_norm _ _
        _ = ‖x‖ := by rw [hnorm, hw.1, mul_one]
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

  have h0 : inP ε (0 : Matrix (Fin n) (Fin n) ℂ) := by simp [inP, inG]
  have horth : ∀ x ∈ lowKSub ε lam σ, (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) *
      ∫ k, ‖⟪x, σ (toMK k) w⟫_ℂ‖ ^ 2 ∂(muK ε) = ‖x‖ ^ 2 := by
    intro x hx
    have hpt : ∀ k : KG ε, ⟪x, σ (toMK k) w⟫_ℂ * ⟪σ (toMK k) w, x⟫_ℂ =
        ((‖⟪x, σ (toMK k) w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [← inner_conj_symm (σ (toMK k) w) x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e := hform 0 h0 x hx x hx
    simp only [NormedSpace.exp_zero, hURep.1.1, ContinuousLinearMap.one_apply, mul_one, hinv,
      Phi_one', one_mul, hpt] at e
    rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at e
    apply Complex.ofReal_injective
    push_cast
    linear_combination -e
  have hsym : (fun k : KG ε => ‖⟪σ (toMK k) w, u⟫_ℂ‖ ^ 2) =
      (fun k : KG ε => ‖⟪u, σ (toMK k) w⟫_ℂ‖ ^ 2) := funext fun k => by rw [norm_inner_symm]
  have hM : 0 ≤ decHS h (rkR ε) (Real.sqrt (hs X)) := by
    unfold GlobalTheory.Dec.decHS
    positivity
  have hmain := weighted_bound (muK ε) (Module.finrank ℂ (lowKSub ε lam σ))
    (fun k => Phi lam ((toMK k)⁻¹ * NormedSpace.exp X * toMK k))
    (fun k => ⟪v, σ (toMK k) w⟫_ℂ) (fun k => ⟪σ (toMK k) w, u⟫_ℂ)
    (decHS h (rkR ε) (Real.sqrt (hs X))) ‖u‖ ‖v‖ hM (norm_nonneg u) (norm_nonneg v)
    (fun k => norm_Phi_le hlam hgap hX (hK k)) (hint v) (by rw [hsym]; exact hint u)
    (horth v hv) (by rw [hsym]; exact horth u hu)
  rw [hform X hX u hu v hv]
  exact hmain
end GlobalTheory.DecGapBound
