-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.shc_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:38:45.643406+00:00
-- url     : https://prove2.me/submissions/3f6668ca-226c-4634-b3e6-60b75d816ffc

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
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


section
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
private theorem six_pow_mul_factorial_le_factorial_two_mul_add_one (k : ℕ) :
    6 ^ k * k.factorial ≤ (2 * k + 1).factorial := by
  induction k with
  | zero => simp
  | succ m ih =>
    have e1 : 6 ^ (m + 1) * (m + 1).factorial = 6 * (m + 1) * (6 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have e2 : (2 * (m + 1) + 1).factorial
        = (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1) * (2 * m + 1).factorial := by
      have h : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
      rw [h, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [e1, e2]
    calc 6 * (m + 1) * (6 ^ m * m.factorial) ≤ 6 * (m + 1) * (2 * m + 1).factorial :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1) * (2 * m + 1).factorial := by
          apply Nat.mul_le_mul_right
          nlinarith
private theorem sq_pow_div_odd_factorial_le_sq_div_six_pow_div_factorial (u : ℝ) (k : ℕ) :
    (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) ≤ (u ^ 2 / 6) ^ k / (k.factorial : ℝ) := by
  have hn : ((6 : ℝ) ^ k * (k.factorial : ℝ)) ≤ ((2 * k + 1).factorial : ℝ) := by
    exact_mod_cast six_pow_mul_factorial_le_factorial_two_mul_add_one k
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (u : ℝ) : 1 ≤ shc u ∧ shc u ≤ Real.exp (u ^ 2 / 6) ∧ shc u ≤ Real.exp |u| := by
  by_cases hu : u = 0
  · subst hu
    simp [shc]
  have hs : HasSum (fun k : ℕ => (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ)) (shc u) := by
    have h := (Real.hasSum_sinh u).div_const u
    rw [shc, if_neg hu]
    have hfun : (fun k : ℕ => (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ))
        = fun k : ℕ => u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) / u := by
      funext k
      have hF : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [← pow_mul, pow_succ]
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [hfun]
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have h := le_hasSum hs 0 (fun j _ => by positivity)
    simpa using h
  · refine hasSum_le_of_sum_le hs (fun s => ?_)
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    calc ∑ k ∈ s, (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ)
        ≤ ∑ k ∈ Finset.range (s.sup id + 1), (u ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range (s.sup id + 1), (u ^ 2 / 6) ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum (fun k _ => sq_pow_div_odd_factorial_le_sq_div_six_pow_div_factorial u k)
      _ ≤ Real.exp (u ^ 2 / 6) := Real.sum_le_exp_of_nonneg (by positivity) _
  · have hc : HasSum (fun k : ℕ => u ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh u) :=
      Real.hasSum_cosh u
    have h1 : shc u ≤ Real.cosh u := hasSum_le (fun k => by
        rw [pow_mul]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast Nat.factorial_le (show 2 * k ≤ 2 * k + 1 by omega))) hs hc
    have h2 : Real.cosh u ≤ Real.exp |u| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have : Real.exp (-|u|) ≤ Real.exp |u| := Real.exp_le_exp.2 (by linarith [abs_nonneg u])
      linarith
    exact h1.trans h2
end ReciprocityTheory.ChartRestriction.DS
