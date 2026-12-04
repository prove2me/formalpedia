-- Prove2me | solution 1 for ExtraConsensus.Sublinear.upsilon_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:51:03.192316+00:00
-- url     : https://prove2.me/submissions/564fdf38-96bc-46ce-a2a7-a89d3706bdc3

import Mathlib
import Definitions.hex_58.hex_07.Def_ExtraConsensus_Sublinear_Model

open Matrix

namespace UpsHelp
open ExtraConsensus.Sublinear

lemma mnormSq_eq_sum_cols {n p : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (y : Stack n p) :
    mnormSq X y = ∑ k, (fun i => y i k) ⬝ᵥ X *ᵥ (fun i => y i k) := by
  unfold mnormSq frob mix
  simp only [PiLp.inner_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

lemma mix_col {n p : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (y : Stack n p) (k : Fin p) :
    (fun i => mix X y i k) = X *ᵥ (fun i => y i k) := by
  funext i
  simp [mix, mulVec, dotProduct]

lemma quad_shift {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hXs : Xᵀ = X)
    (hX1 : X *ᵥ (fun _ => (1 : ℝ)) = 0) (w : Fin n → ℝ) (c : ℝ) :
    (w + c • fun _ => (1 : ℝ)) ⬝ᵥ X *ᵥ (w + c • fun _ => (1 : ℝ)) = w ⬝ᵥ X *ᵥ w := by
  have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ X *ᵥ w = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hXs, hX1, zero_dotProduct]
  rw [mulVec_add, mulVec_smul, hX1, smul_zero, add_zero, add_dotProduct, smul_dotProduct, h1,
    smul_zero, add_zero]

lemma quad_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (s : ℝ) :
    (s • u) ⬝ᵥ X *ᵥ (s • u) = s ^ 2 * (u ⬝ᵥ X *ᵥ u) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma key {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hker : ∀ v, A *ᵥ v = 0 → ∃ c : ℝ, v = fun _ => c) (hAs : Aᵀ = A)
    (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = 0) (hMs : Mᵀ = M) (hM1 : M *ᵥ (fun _ => (1 : ℝ)) = 0) :
    ∃ υ : ℝ, 0 < υ ∧ ∀ v, v ⬝ᵥ M *ᵥ v ≤ υ * (v ⬝ᵥ A *ᵥ v) := by
  set S : Set (Fin n → ℝ) := Metric.sphere 0 1 ∩ {u | ∑ i, u i = 0} with hS
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hcA : Continuous fun u : Fin n → ℝ => u ⬝ᵥ A *ᵥ u := by fun_prop
  have hcM : Continuous fun u : Fin n → ℝ => u ⬝ᵥ M *ᵥ u := by fun_prop
  have hpos : ∀ u ∈ S, 0 < u ⬝ᵥ A *ᵥ u := by
    intro u hu
    have h0 : 0 ≤ u ⬝ᵥ A *ᵥ u := by simpa using hA.dotProduct_mulVec_nonneg u
    refine lt_of_le_of_ne h0 fun h => ?_
    have hAu : A *ᵥ u = 0 := (hA.dotProduct_mulVec_zero_iff (x := u)).1 (by simpa using h.symm)
    obtain ⟨c, rfl⟩ := hker u hAu
    obtain ⟨hn1, hsum⟩ := hu
    simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Subsingleton.elim (fun _ : Fin 0 => c) 0, mem_sphere_zero_iff_norm, norm_zero] at hn1
      exact zero_ne_one hn1
    · have hc : c = 0 := by
        rcases mul_eq_zero.1 hsum with h | h
        · exact absurd h (by positivity)
        · exact h
      subst hc
      rw [show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, mem_sphere_zero_iff_norm, norm_zero] at hn1
      exact zero_ne_one hn1
  have hS_ineq : ∃ υ : ℝ, 0 < υ ∧ ∀ u ∈ S, u ⬝ᵥ M *ᵥ u ≤ υ * (u ⬝ᵥ A *ᵥ u) := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨u0, hu0, hmin⟩ := hSc.exists_isMinOn hne hcA.continuousOn
    obtain ⟨K, hK⟩ := hSc.bddAbove_image hcM.continuousOn
    set m := u0 ⬝ᵥ A *ᵥ u0
    have hm : 0 < m := hpos u0 hu0
    refine ⟨max K 0 / m + 1, by positivity, fun u hu => ?_⟩
    have hle : u ⬝ᵥ M *ᵥ u ≤ max K 0 := (hK ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    have hmu : m ≤ u ⬝ᵥ A *ᵥ u := hmin hu
    have hupos := hpos u hu
    have : max K 0 ≤ max K 0 / m * (u ⬝ᵥ A *ᵥ u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hmu (le_max_right _ _)
    nlinarith
  obtain ⟨υ, hυ, hυS⟩ := hS_ineq
  refine ⟨υ, hυ, fun v => ?_⟩
  set c : ℝ := (∑ i, v i) / n
  set w : Fin n → ℝ := v - c • fun _ => (1 : ℝ)
  have hvw : v = w + c • fun _ => (1 : ℝ) := by simp [w]
  have hw : ∑ i, w i = 0 := by
    simp only [w, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · field_simp; ring
  rw [hvw, quad_shift M hMs hM1, quad_shift A hAs hA1]
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0]
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 h0
  set u : Fin n → ℝ := ‖w‖⁻¹ • w
  have hu : u ∈ S := by
    refine ⟨?_, ?_⟩
    · simp [u, norm_smul, hnorm.ne']
    · simp [u, ← Finset.mul_sum, hw]
  have hwu : w = ‖w‖ • u := by simp [u, smul_smul, hnorm.ne']
  have eM : w ⬝ᵥ M *ᵥ w = ‖w‖ ^ 2 * (u ⬝ᵥ M *ᵥ u) := by rw [← quad_smul, ← hwu]
  have eA : w ⬝ᵥ A *ᵥ w = ‖w‖ ^ 2 * (u ⬝ᵥ A *ᵥ u) := by rw [← quad_smul, ← hwu]
  rw [eM, eA]
  have := hυS u hu
  have h2 : 0 ≤ ‖w‖ ^ 2 := by positivity
  nlinarith

end UpsHelp

theorem solution {n p : ℕ} (Gr : SimpleGraph (Fin n)) (W Wt : Matrix (Fin n) (Fin n) ℝ)
    (hA1 : ExtraConsensus.Sublinear.MixingAssumption Gr W Wt) :
    ∃ υ : ℝ, 0 < υ ∧ ∀ y : ExtraConsensus.Sublinear.Stack n p,
      ExtraConsensus.Sublinear.mnormSq Wt (ExtraConsensus.Sublinear.mix (1 - Wt) y) =
          ExtraConsensus.Sublinear.mnormSq ((1 - Wt) * Wt * (1 - Wt)) y ∧
        ExtraConsensus.Sublinear.mnormSq Wt (ExtraConsensus.Sublinear.mix (1 - Wt) y) ≤
          υ * ExtraConsensus.Sublinear.mnormSq (Wt - W) y := by
  obtain ⟨υ, hυ, hk⟩ := UpsHelp.key (Wt - W) ((1 - Wt) * Wt * (1 - Wt)) hA1.Wt_ge_W
    (fun v hv => (hA1.null_W_sub_Wt v).1 (by rw [← neg_sub, neg_mulVec, hv, neg_zero]))
    (by rw [transpose_sub, hA1.symm_W, hA1.symm_Wt])
    (by
      have := (hA1.null_W_sub_Wt (fun _ => (1 : ℝ))).2 ⟨1, rfl⟩
      rw [← neg_sub, neg_mulVec, this, neg_zero])
    (by rw [transpose_mul, transpose_mul, transpose_sub, transpose_one, hA1.symm_Wt, mul_assoc])
    (by rw [← mulVec_mulVec, hA1.null_one_sub_Wt, mulVec_zero])
  have hsym : (1 - Wt)ᵀ = 1 - Wt := by rw [transpose_sub, transpose_one, hA1.symm_Wt]
  have heq : ∀ y : ExtraConsensus.Sublinear.Stack n p,
      ExtraConsensus.Sublinear.mnormSq Wt (ExtraConsensus.Sublinear.mix (1 - Wt) y) =
        ExtraConsensus.Sublinear.mnormSq ((1 - Wt) * Wt * (1 - Wt)) y := by
    intro y
    rw [UpsHelp.mnormSq_eq_sum_cols, UpsHelp.mnormSq_eq_sum_cols]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [UpsHelp.mix_col, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (1 - Wt),
      ← mulVec_transpose, hsym]
  refine ⟨υ, hυ, fun y => ⟨heq y, ?_⟩⟩
  rw [heq, UpsHelp.mnormSq_eq_sum_cols, UpsHelp.mnormSq_eq_sum_cols, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hk _
