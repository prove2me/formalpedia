-- Prove2me | solution 1 for GlobalTheory.TailBound.abs_kap_chLie_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:50.214704+00:00
-- url     : https://prove2.me/submissions/39951a9c-3914-4243-a137-b655e97a6622

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Theorems.hex_6d.hex_7b.Thm_GlobalTheory_TailBound_kap_C_mul
import Theorems.hex_97.hex_57.Thm_GlobalTheory_TailBound_abs_kap_block_le
import Theorems.hex_fd.hex_6f.Thm_GlobalTheory_TailBound_card_small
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
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
open Classical
variable {D : D7} (Y : ShimX D.what₂.Tau)
namespace GlobalTheory.TailBound
theorem _root_.solution (u : D.what₂.Tau → Fin Y.N → ℝ) (k m : ℕ) (hm : 1 ≤ m) (σ : EmbC D)
    (Q : MvPolynomial (D.what₂.Tau × Fin Y.N) ℝ) (M : ℝ)
    (hM : ∀ τ' i, inSmall Y i → |kap u k (X (τ', i) ^ m) Q| ≤ M) :
    (m.factorial : ℝ) * |kap u k (chLie Y.j m σ) Q| ≤ jS Y * M := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have key : ∀ (τ' : D.what₂.Tau) (T : Finset (Fin Y.N)),
      (T = univ.filter (fun i : Fin Y.N => inSmall Y i) ∨
        T = (univ.filter (fun i : Fin Y.N => inSmall Y i))ᶜ) →
      |kap u k (∑ i ∈ T, X (τ', i) ^ m) Q| ≤ jS Y * M := by
    intro τ' T hT
    have := abs_kap_block_le u k m hm τ' _ T hT Q M (fun i hi => hM τ' i (mem_filter.1 hi).2)
    rwa [card_small] at this
  rcases σ with τ' | τ'
  · have e : chLie Y.j m (Sum.inl τ' : EmbC D) = C ((m.factorial : ℝ)⁻¹) *
        ∑ i ∈ univ.filter (fun i : Fin Y.N => (i : ℕ) < Y.j), X (τ', i) ^ m := rfl
    rw [e, kap_C_mul, abs_mul, abs_of_pos (inv_pos.2 hf), ← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
    apply key
    by_cases h : Y.j ≤ Y.N - Y.j
    · left; ext i; simp [inSmall, h]
    · right; ext i; simp [inSmall, h]
  · have e : chLie Y.j m (Sum.inr τ' : EmbC D) = C ((m.factorial : ℝ)⁻¹) * (C ((-1 : ℝ) ^ m) *
        ∑ i ∈ univ.filter (fun i : Fin Y.N => Y.j ≤ (i : ℕ)), X (τ', i) ^ m) := by
      change C ((m.factorial : ℝ)⁻¹) *
        ∑ i ∈ univ.filter (fun i : Fin Y.N => Y.j ≤ (i : ℕ)), (-X (τ', i)) ^ m = _
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [neg_pow]; simp
    rw [e, kap_C_mul, kap_C_mul, abs_mul, abs_of_pos (inv_pos.2 hf), ← mul_assoc,
      mul_inv_cancel₀ hf.ne', one_mul, abs_mul, abs_neg_one_pow, one_mul]
    apply key
    by_cases h : Y.j ≤ Y.N - Y.j
    · right; ext i; simp [inSmall, h]
    · left; ext i; simp [inSmall, h]
end GlobalTheory.TailBound
