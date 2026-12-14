-- Prove2me | solution 1 for UniformPrecSched.Makespan.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:08:02.331148+00:00
-- url     : https://prove2.me/submissions/f2b41110-ae75-485f-98cc-7cf025683ffb

import Mathlib
import Definitions.hex_90.hex_0e.Def_UniformPrecSched_Makespan_Model
import Definitions.hex_05.hex_f2.Def_UniformPrecSched_Makespan_LP
set_option autoImplicit false

namespace UniformPrecSched.Makespan

lemma classSpeed_pos'' {n m : ℕ} (I : Instance n m) (κ : Fin (numSpeeds I)) :
    0 < classSpeed I κ := by
  have h : classSpeed I κ ∈ speedSet I := Finset.orderEmbOfFin_mem _ _ _
  unfold speedSet at h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  rw [← hi]; exact I.s_pos i

lemma classCount_pos' {n m : ℕ} (I : Instance n m) (κ : Fin (numSpeeds I)) :
    0 < classCount I κ := by
  have h : classSpeed I κ ∈ speedSet I := Finset.orderEmbOfFin_mem _ _ _
  unfold speedSet at h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  unfold classCount
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

lemma pbar_pos' {n m : ℕ} (I : Instance n m) (x : Fin (numSpeeds I) → Fin n → ℝ)
    (h1 : ∀ j, ∑ κ, x κ j = 1) (h6 : ∀ κ j, 0 ≤ x κ j) (j : Fin n) : 0 < pbar I x j := by
  have hp := I.p_pos j
  have hs := classSpeed_pos'' I
  have hnn : 0 ≤ pbar I x j := Finset.sum_nonneg fun κ _ =>
    mul_nonneg (div_pos hp (hs κ)).le (h6 κ j)
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    unfold pbar at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun κ _ =>
      mul_nonneg (div_pos hp (hs κ)).le (h6 κ j))).1 h.symm
    have : ∑ κ, x κ j = 0 := Finset.sum_eq_zero fun κ _ => by
      rcases mul_eq_zero.1 (hz κ (Finset.mem_univ _)) with h | h
      · exact absurd h (div_pos hp (hs κ)).ne'
      · exact h
    rw [h1 j] at this; exact one_ne_zero this

theorem main {n m : ℕ} (I : Instance n m) (x : Fin (numSpeeds I) → Fin n → ℝ)
    (C : Fin n → ℝ) (D : ℝ) (hLP : LPFeasible I x C D) (k : Assignment I)
    (hk : IsLPAssignment I x (Real.sqrt (numSpeeds I) + 1) k) :
    ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * ∑ j, I.p j * xhat I k κ j ≤
      ((numSpeeds I : ℝ) + Real.sqrt (numSpeeds I)) * D := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hLP
  set γ := Real.sqrt (numSpeeds I : ℝ) + 1 with hγ
  have hKpos : 0 < numSpeeds I := by
    unfold numSpeeds speedSet
    apply Finset.card_pos.2
    exact ⟨I.s ⟨0, I.m_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsq : 0 < Real.sqrt (numSpeeds I : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hKpos)
  have hsq2 : Real.sqrt (numSpeeds I : ℝ) * Real.sqrt (numSpeeds I : ℝ) = (numSpeeds I : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hγpos : 0 < γ := by linarith
  have hs := classSpeed_pos'' I
  have hc : ∀ κ, 0 < ((classCount I κ : ℝ) * classSpeed I κ) := fun κ =>
    mul_pos (by exact_mod_cast classCount_pos' I κ) (hs κ)
  -- per-job inequality
  have hjob : ∀ j, Real.sqrt (numSpeeds I : ℝ) * ((1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j)
      ≤ γ * ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) := by
    intro j
    have hp := I.p_pos j
    set N : Finset (Fin (numSpeeds I)) := Finset.univ.filter fun κ => κ ∉ badSet I x γ j with hN
    set B : Finset (Fin (numSpeeds I)) := badSet I x γ j with hB
    have hpb := pbar_pos' I x h1 h6 j
    have hsplit : ∀ f : Fin (numSpeeds I) → ℝ, ∑ κ, f κ = ∑ κ ∈ N, f κ + ∑ κ ∈ B, f κ := by
      intro f
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (numSpeeds I)))
        (fun κ => κ ∉ badSet I x γ j) f
      rw [← this]
      congr 1
      simp [hB, hN]
    -- Markov on bad set
    have hbad : γ * pbar I x j * ∑ κ ∈ B, x κ j ≤ pbar I x j := by
      rw [Finset.mul_sum]
      calc ∑ κ ∈ B, γ * pbar I x j * x κ j ≤ ∑ κ ∈ B, I.p j / classSpeed I κ * x κ j := by
            refine Finset.sum_le_sum fun κ hκ => ?_
            have : γ * pbar I x j < I.p j / classSpeed I κ := by
              simpa [hB, badSet] using hκ
            exact mul_le_mul_of_nonneg_right this.le (h6 κ j)
        _ ≤ ∑ κ, I.p j / classSpeed I κ * x κ j := by
            rw [hsplit]
            have : 0 ≤ ∑ κ ∈ N, I.p j / classSpeed I κ * x κ j :=
              Finset.sum_nonneg fun κ _ => mul_nonneg (div_pos hp (hs κ)).le (h6 κ j)
            linarith
        _ = pbar I x j := rfl
    have hbad' : γ * ∑ κ ∈ B, x κ j ≤ 1 := by
      have : (γ * ∑ κ ∈ B, x κ j) * pbar I x j ≤ 1 * pbar I x j := by nlinarith
      exact le_of_mul_le_mul_right this hpb
    have hNmass : 1 - 1 / γ ≤ ∑ κ ∈ N, x κ j := by
      have := hsplit (fun κ => x κ j)
      rw [h1 j] at this
      have h' : ∑ κ ∈ B, x κ j ≤ 1 / γ := by
        rw [le_div_iff₀ hγpos]; linarith
      linarith
    -- maximality
    have hmax : ∀ κ ∈ N, (1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j
        ≤ (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * I.p j := by
      intro κ hκ
      have hκ' : κ ∉ badSet I x γ j := (Finset.mem_filter.1 hκ).2
      have := (hk j).2 κ hκ'
      have e1 : classSpeed I κ * (classCount I κ : ℝ) = (classCount I κ : ℝ) * classSpeed I κ := mul_comm _ _
      have e2 : classSpeed I (k j) * (classCount I (k j) : ℝ) = (classCount I (k j) : ℝ) * classSpeed I (k j) := mul_comm _ _
      rw [e1, e2] at this
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (hc κ) this) hp.le
    set a := (1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j with ha
    have ha0 : 0 ≤ a := mul_nonneg (div_nonneg zero_le_one (hc _).le) hp.le
    have hsum : a * ∑ κ ∈ N, x κ j ≤ ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) := by
      rw [hsplit (fun κ => (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j))]
      have hB0 : 0 ≤ ∑ κ ∈ B, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) :=
        Finset.sum_nonneg fun κ _ => mul_nonneg (div_nonneg zero_le_one (hc κ).le)
          (mul_nonneg hp.le (h6 κ j))
      have : a * ∑ κ ∈ N, x κ j ≤ ∑ κ ∈ N, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun κ hκ => ?_
        calc a * x κ j ≤ ((1 / ((classCount I κ : ℝ) * classSpeed I κ)) * I.p j) * x κ j :=
              mul_le_mul_of_nonneg_right (hmax κ hκ) (h6 κ j)
          _ = _ := by ring
      linarith
    have hg : Real.sqrt (numSpeeds I : ℝ) = γ * (1 - 1 / γ) := by
      field_simp; rw [hγ]; ring
    calc Real.sqrt (numSpeeds I : ℝ) * a = γ * ((1 - 1 / γ) * a) := by rw [hg]; ring
      _ ≤ γ * (a * ∑ κ ∈ N, x κ j) := by
          apply mul_le_mul_of_nonneg_left _ hγpos.le
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hγpos.le
  -- rewrite LHS
  have hL : ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * ∑ j, I.p j * xhat I k κ j
      = ∑ j, (1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [xhat]
  have hR : ∑ j, ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j)
      ≤ (numSpeeds I : ℝ) * D := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ κ : Fin (numSpeeds I), D := Finset.sum_le_sum fun κ _ => by
          rw [← Finset.mul_sum]; exact h2 κ
      _ = (numSpeeds I : ℝ) * D := by simp
  rw [hL]
  have hfin : Real.sqrt (numSpeeds I : ℝ) * ∑ j, (1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j
      ≤ γ * ((numSpeeds I : ℝ) * D) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ j, γ * ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) :=
          Finset.sum_le_sum fun j _ => hjob j
      _ = γ * ∑ j, ∑ κ, (1 / ((classCount I κ : ℝ) * classSpeed I κ)) * (I.p j * x κ j) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hγpos.le
  have : Real.sqrt (numSpeeds I : ℝ) * ∑ j, (1 / ((classCount I (k j) : ℝ) * classSpeed I (k j))) * I.p j
      ≤ Real.sqrt (numSpeeds I : ℝ) * (((numSpeeds I : ℝ) + Real.sqrt (numSpeeds I : ℝ)) * D) := by
    refine hfin.trans (le_of_eq ?_)
    rw [hγ]
    generalize Real.sqrt (numSpeeds I : ℝ) = r at hsq2 ⊢
    rw [← hsq2]; ring
  exact le_of_mul_le_mul_left this hsq

end UniformPrecSched.Makespan

theorem solution {n m : ℕ} (I : UniformPrecSched.Makespan.Instance n m)
    (x : Fin (UniformPrecSched.Makespan.numSpeeds I) → Fin n → ℝ)
    (C : Fin n → ℝ) (D : ℝ) (hLP : UniformPrecSched.Makespan.LPFeasible I x C D)
    (k : UniformPrecSched.Makespan.Assignment I)
    (hk : UniformPrecSched.Makespan.IsLPAssignment I x
      (Real.sqrt (UniformPrecSched.Makespan.numSpeeds I) + 1) k) :
    ∑ κ, (1 / ((UniformPrecSched.Makespan.classCount I κ : ℝ) *
        UniformPrecSched.Makespan.classSpeed I κ)) *
        ∑ j, I.p j * UniformPrecSched.Makespan.xhat I k κ j ≤
      ((UniformPrecSched.Makespan.numSpeeds I : ℝ) +
        Real.sqrt (UniformPrecSched.Makespan.numSpeeds I)) * D :=
  UniformPrecSched.Makespan.main I x C D hLP k hk
