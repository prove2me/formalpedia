-- Prove2me | solution 1 for GlobalTheory.ExpChartExpanding.orderedProductExp_expanding_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:26.638134+00:00
-- url     : https://prove2.me/submissions/b8f6c19d-0d49-4ef6-b4e8-3cf75f1095ee

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_ExpChartExpanding_norm_prod_sub_prod_sub_le
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_ExpChartExpanding_hs_eq_trace
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_ExpChartExpanding_hs_sum_smul
import Theorems.hex_26.hex_5b.Thm_GlobalTheory_ExpChartExpanding_sqrt_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.ExpChartExpanding
theorem _root_.solution (n : ℕ) (E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (hs0 : 0 ≤ s)
    (h : ∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0)
    (t t' : Fin (n ^ 2) → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 s ∧ t' i ∈ Set.Icc 0 s) :
    Real.sqrt (∑ i, (t i - t' i) ^ 2) * (1 - n * (Real.exp (3 * n ^ 2 * s) - 1)) ≤
      Real.sqrt (hs ((List.ofFn fun i => NormedSpace.exp (t i • E i)).prod -
        (List.ofFn fun i => NormedSpace.exp (t' i • E i)).prod)) := by
  have hE : ∀ i, ‖E i‖ ≤ 1 := fun i => by
    rw [← sqrt_hs, hs_eq_trace, h]; simp
  have key := norm_prod_sub_prod_sub_le (A := Matrix (Fin n) (Fin n) ℂ) (n ^ 2) E t t' hE
    (fun i => (ht i).1) (fun i => (ht i).2)
  have hS : ‖∑ i, (t i - t' i) • E i‖ = Real.sqrt (∑ i, (t i - t' i) ^ 2) := by
    rw [← sqrt_hs, hs_sum_smul E h]
  have hL : ∑ i, |t i - t' i| ≤ n * Real.sqrt (∑ i, (t i - t' i) ^ 2) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |t i - t' i|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h1
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast h1
  have hb : Real.exp (((n ^ 2 : ℕ) : ℝ) * s) - 1 ≤ Real.exp (3 * n ^ 2 * s) - 1 := by
    have : ((n ^ 2 : ℕ) : ℝ) * s ≤ 3 * n ^ 2 * s := by
      push_cast
      have : 0 ≤ (n : ℝ) ^ 2 * s := by positivity
      linarith
    linarith [Real.exp_le_exp.2 this]
  have hb0 : 0 ≤ Real.exp (((n ^ 2 : ℕ) : ℝ) * s) - 1 := by
    have : 0 ≤ ((n ^ 2 : ℕ) : ℝ) * s := by positivity
    linarith [Real.add_one_le_exp (((n ^ 2 : ℕ) : ℝ) * s)]
  have k := key.trans (mul_le_mul hL hb hb0 (by positivity))
  have fin : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, X = Y →
      ‖X - ∑ i, (t i - t' i) • E i‖ ≤
        n * Real.sqrt (∑ i, (t i - t' i) ^ 2) * (Real.exp (3 * n ^ 2 * s) - 1) →
      Real.sqrt (∑ i, (t i - t' i) ^ 2) * (1 - n * (Real.exp (3 * n ^ 2 * s) - 1)) ≤
        Real.sqrt (hs Y) := by
    rintro X _ rfl hX
    rw [sqrt_hs]
    have tri := norm_sub_norm_le (∑ i, (t i - t' i) • E i) X
    rw [norm_sub_rev, hS] at tri
    linarith
  exact fin _ _ rfl k
end GlobalTheory.ExpChartExpanding
