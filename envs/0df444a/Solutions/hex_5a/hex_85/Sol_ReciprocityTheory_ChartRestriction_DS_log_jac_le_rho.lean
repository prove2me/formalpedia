-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.log_jac_le_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:38:14.501126+00:00
-- url     : https://prove2.me/submissions/354ecb78-94f7-4019-bdce-7529f39ae439

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Theorems.hex_83.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_shc_bounds
import Theorems.hex_7d.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_jacobian_le_exp
import Theorems.hex_f4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_jac_ge_one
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
private theorem sum_pev_sq_le_hs_pmat {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    ∑ a : Fin n, pev z a ^ 2 ≤ hs (pmat z) := by
  have hA := pmat_isHermitian z
  have hpev : ∀ a, pev z a = hA.eigenvalues a := fun a => rfl
  set A := pmat z with hAdef
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hUdef
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hDdef
  have hspec : A = U * D * star U := by
    have h0 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hAA2 : (A * A).trace = (D * D).trace := by
    have e : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
            simp only [mul_assoc]
        _ = U * (D * D) * star U := by rw [hU]; simp only [mul_one, mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul]
  have hD : (D * D).trace = ∑ a : Fin n, (RCLike.ofReal (hA.eigenvalues a) : ℂ) ^ 2 := by
    rw [hDdef, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Function.comp_apply, sq]
  have hAA : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j * star (A i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hA.apply j i]
  have hmain : ∑ a : Fin n, (RCLike.ofReal (hA.eigenvalues a) : ℂ) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, A i j * star (A i j) := by
    rw [← hAA, hAA2, hD]
  have hre := congrArg (fun w : ℂ => RCLike.re w) hmain
  simp only [map_sum, RCLike.star_def, RCLike.mul_conj] at hre
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
  simp only [hpev]
  unfold S7.hs
  exact le_of_eq hre
private theorem sum_pairs_abs_sub_le_pred_mul_sum_abs (x : Fin n → ℝ) :
    ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x a - x b|
      ≤ ((n : ℝ) - 1) * ∑ a : Fin n, |x a| := by
  have h1 : ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x a - x b|
      ≤ ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), (|x a| + |x b|) :=
    Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (x a), le_abs_self (x b), neg_abs_le (x a),
        neg_abs_le (x b)]))
  have e1 : ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), (|x a| + |x b|)
      = ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x a|
        + ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x b| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib)
  have hsym : ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x b|
      = ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => b < a), |x a| := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hcount : ∀ a : Fin n,
      ∑ b : Fin n, ((if a < b then |x a| else 0) + (if b < a then |x a| else 0))
        = ((n : ℝ) - 1) * |x a| := by
    intro a
    have hpt : ∀ b : Fin n, (if a < b then |x a| else 0) + (if b < a then |x a| else 0)
        = |x a| - (if b = a then |x a| else 0) := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne', not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne, not_lt.2 h.le]
    rw [Finset.sum_congr rfl (fun b _ => hpt b)]
    first
      | (simp [Finset.sum_sub_distrib]; done)
      | (simp [Finset.sum_sub_distrib]; ring)
  have e2 : ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |x a|
        + ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => b < a), |x a|
      = ((n : ℝ) - 1) * ∑ a : Fin n, |x a| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact hcount a
  linarith [h1, e1, hsym, e2]
private theorem pmat_eq_zero_of_sign_eq {ε : Fin n → Bool} (z : PCoord ε → ℂ) (a b : Fin n)
    (h : ε a = ε b) : pmat z a b = 0 := by
  unfold pmat
  simp [h]
private theorem matrix_rank_add_le' (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (P + Q).rank ≤ P.rank + Q.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (P + Q).mulVecLin
      ≤ LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have e : (P + Q).mulVecLin v = P.mulVecLin v + Q.mulVecLin v := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [e]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
private theorem rank_pmat_le_two_mul_q0_count {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    (pmat z).rank ≤ 2 * q0 ε := by
  set dT : Fin n → ℂ := fun a => if ε a = true then 1 else 0 with hdT
  set dF : Fin n → ℂ := fun a => if ε a = false then 1 else 0 with hdF
  have hsplit : pmat z
      = diagonal dT * pmat z * diagonal dF + diagonal dF * pmat z * diagonal dT := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hdT, hdF]
    by_cases h : ε a = ε b
    · rw [pmat_eq_zero_of_sign_eq z a b h]; simp
    · cases ha : ε a <;> cases hb : ε b <;> simp_all
  have hT : (diagonal dT).rank = pOf ε := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    unfold pOf
    congr 1
    ext a
    by_cases hε : ε a = true <;> simp [hdT, hε]
  have hF : (diagonal dF).rank = qOf ε := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    unfold qOf
    congr 1
    ext a
    by_cases hε : ε a = false <;> simp [hdF, hε]
  have h1 : (diagonal dT * pmat z * diagonal dF).rank ≤ q0 ε := by
    unfold S7.q0
    refine le_min ?_ ?_
    · calc _ ≤ (diagonal dT * pmat z).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (diagonal dT).rank := Matrix.rank_mul_le_left _ _
        _ = pOf ε := hT
    · calc _ ≤ (diagonal dF).rank := Matrix.rank_mul_le_right _ _
        _ = qOf ε := hF
  have h2 : (diagonal dF * pmat z * diagonal dT).rank ≤ q0 ε := by
    unfold S7.q0
    refine le_min ?_ ?_
    · calc _ ≤ (diagonal dT).rank := Matrix.rank_mul_le_right _ _
        _ = pOf ε := hT
    · calc _ ≤ (diagonal dF * pmat z).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (diagonal dF).rank := Matrix.rank_mul_le_left _ _
        _ = qOf ε := hF
  calc (pmat z).rank
      = (diagonal dT * pmat z * diagonal dF + diagonal dF * pmat z * diagonal dT).rank := by
        rw [← hsplit]
    _ ≤ _ := matrix_rank_add_le' _ _
    _ ≤ q0 ε + q0 ε := Nat.add_le_add h1 h2
    _ = 2 * q0 ε := by ring
private theorem sum_abs_pev_le_sqrt_two_q0_mul_sqrt_hs {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    ∑ a : Fin n, |pev z a| ≤ Real.sqrt (2 * (q0 ε : ℝ)) * Real.sqrt (hs (pmat z)) := by
  have hA := pmat_isHermitian z
  have hcard : ((univ.filter (fun a : Fin n => pev z a ≠ 0)).card : ℝ) ≤ 2 * (q0 ε : ℝ) := by
    have h1 := hA.rank_eq_card_non_zero_eigs
    have h2 := rank_pmat_le_two_mul_q0_count z
    rw [h1, Fintype.card_subtype] at h2
    exact_mod_cast h2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun a : Fin n => if pev z a ≠ 0 then (1 : ℝ) else 0) (fun a => |pev z a|)
  have e1 : ∑ a : Fin n, (if pev z a ≠ 0 then (1 : ℝ) else 0) * |pev z a|
      = ∑ a : Fin n, |pev z a| := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : pev z a = 0 <;> simp [h]
  have e2 : ∑ a : Fin n, (if pev z a ≠ 0 then (1 : ℝ) else 0) ^ 2
      = ((univ.filter (fun a : Fin n => pev z a ≠ 0)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : pev z a = 0 <;> simp [h]
  have e3 : ∑ a : Fin n, |pev z a| ^ 2 = ∑ a : Fin n, pev z a ^ 2 := by
    simp only [sq_abs]
  rw [e1, e2, e3] at hcs
  have hsq := sum_pev_sq_le_hs_pmat z
  have hq : (0 : ℝ) ≤ 2 * (q0 ε : ℝ) := by positivity
  have hs0 : (0 : ℝ) ≤ ∑ a : Fin n, pev z a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hfin : (∑ a : Fin n, |pev z a|) ^ 2 ≤ 2 * (q0 ε : ℝ) * hs (pmat z) :=
    hcs.trans (mul_le_mul hcard hsq hs0 hq)
  rw [← Real.sqrt_mul hq]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hfin)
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
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    Real.log (Jac z) ≤ ((n : ℝ) - 1) * rhoP z := by
  have h := jacobian_le_exp z (fun u => |u|) (fun u => (shc_bounds u).2.2)
  have hpos : 0 < Jac z := lt_of_lt_of_le zero_lt_one (jac_ge_one z)
  rw [Real.log_le_iff_le_exp hpos]
  refine h.trans (Real.exp_le_exp.2 ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [rhoP, S7.hs]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc ∑ a : Fin n, ∑ b ∈ univ.filter (fun b : Fin n => a < b), |pev z a - pev z b|
      ≤ ((n : ℝ) - 1) * ∑ a : Fin n, |pev z a| := sum_pairs_abs_sub_le_pred_mul_sum_abs (pev z)
    _ ≤ ((n : ℝ) - 1) * rhoP z := mul_le_mul_of_nonneg_left (sum_abs_pev_le_sqrt_two_q0_mul_sqrt_hs z) hn1
end ReciprocityTheory.ChartRestriction.DS
