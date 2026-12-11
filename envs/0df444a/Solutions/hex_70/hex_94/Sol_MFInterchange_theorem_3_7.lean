-- Prove2me | solution 1 for MFInterchange.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:17:08.95745+00:00
-- url     : https://prove2.me/submissions/4f94b4b4-b4fd-461b-9bf6-22b63227a315

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_f5.hex_4a.Thm_MFInterchange_corollary_C_7

open Matrix Filter Topology

namespace T37Aux
open MFInterchange

lemma two_log_lt (x : ℝ) (hx : 1 < x) : 2 * Real.log x < x - 1 / x := by
  have h1 : 0 < Real.log x := Real.log_pos hx
  have h2 := Real.self_lt_sinh_iff.mpr h1
  rw [Real.sinh_log (by linarith)] at h2
  rw [one_div]; linarith

/-- numerator of `βd'`. -/
noncomputable def N (d : ℕ) (r : ℝ) : ℝ := r + d - 2 - (d - 1) / r - d * Real.log r

lemma hasDerivAt_N (d : ℕ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (N d) (1 + (d - 1) / r ^ 2 - d / r) r := by
  have h1 : HasDerivAt (fun t : ℝ => t + d - 2) 1 r := by
    simpa using ((hasDerivAt_id r).add_const ((d : ℝ) - 2))
  have h2 : HasDerivAt (fun t : ℝ => ((d : ℝ) - 1) / t) (-((d - 1) / r ^ 2)) r := by
    have := (hasDerivAt_inv hr.ne').const_mul ((d : ℝ) - 1)
    simp only [div_eq_mul_inv]
    refine this.congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun t : ℝ => (d : ℝ) * Real.log t) (d * r⁻¹) r :=
    (Real.hasDerivAt_log hr.ne').const_mul _
  have e : N d = fun t => (t + d - 2) - (d - 1) / t - d * Real.log t := by
    funext t; simp only [N]
  rw [e]
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  simp only [div_eq_mul_inv]; ring

lemma hasDerivAt_βd (d : ℕ) (r : ℝ) (hr : 1 < r) :
    HasDerivAt (βd d) (N d r / (r - 1) ^ 2) r := by
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (t + d - 1) / (t - 1)) ((1 * (r - 1) - (r + d - 1) * 1) / (r - 1) ^ 2) r := by
    have ha : HasDerivAt (fun t : ℝ => t + d - 1) 1 r := by
      simpa using ((hasDerivAt_id r).add_const ((d : ℝ) - 1))
    have hb : HasDerivAt (fun t : ℝ => t - 1) 1 r := by
      simpa using ((hasDerivAt_id r).sub_const (1 : ℝ))
    exact ha.div hb hr1
  have e : βd d = fun t => (t + d - 1) / (t - 1) * Real.log t := by
    funext t; simp only [βd]
  rw [e]
  refine (h1.mul (Real.hasDerivAt_log hr0.ne')).congr_deriv ?_
  simp only [N]; field_simp; ring

lemma continuousOn_βd (d : ℕ) : ContinuousOn (βd d) (Set.Ioi 1) := by
  intro r hr
  exact (hasDerivAt_βd d r hr).continuousAt.continuousWithinAt

lemma continuousOn_N (d : ℕ) : ContinuousOn (N d) (Set.Ioi 0) := by
  intro r hr
  exact (hasDerivAt_N d r hr).continuousAt.continuousWithinAt

lemma N_one (d : ℕ) : N d 1 = 0 := by simp [N]; ring

lemma N_anti (d : ℕ) (_hd : 3 ≤ d) : StrictAntiOn (N d) (Set.Icc 1 ((d : ℝ) - 1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (continuousOn_N d).mono (fun t ht => lt_of_lt_of_le one_pos ht.1)
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨h1, h2⟩ := ht
    rw [(hasDerivAt_N d t (by linarith)).deriv]
    have ht0 : 0 < t := by linarith
    have : 1 + ((d : ℝ) - 1) / t ^ 2 - d / t = (t - 1) * (t - (d - 1)) / t ^ 2 := by
      field_simp; ring
    rw [this]
    apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

lemma N_mono (d : ℕ) (hd : 3 ≤ d) : StrictMonoOn (N d) (Set.Ici ((d : ℝ) - 1)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuousOn_N d).mono (fun t ht => by simp only [Set.mem_Ici] at ht; simp only [Set.mem_Ioi]; linarith)
  · intro t ht
    rw [interior_Ici] at ht
    simp only [Set.mem_Ioi] at ht
    rw [(hasDerivAt_N d t (by linarith)).deriv]
    have ht0 : 0 < t := by linarith
    have : 1 + ((d : ℝ) - 1) / t ^ 2 - d / t = (t - 1) * (t - (d - 1)) / t ^ 2 := by
      field_simp; ring
    rw [this]
    apply div_pos _ (by positivity)
    exact mul_pos (by linarith) (by linarith)

lemma N_sq_pos (d : ℕ) (hd : 3 ≤ d) : 0 < N d (((d : ℝ) - 1) ^ 2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h := two_log_lt ((d : ℝ) - 1) (by linarith)
  have hl : Real.log (((d : ℝ) - 1) ^ 2) = 2 * Real.log ((d : ℝ) - 1) := by
    rw [Real.log_pow]; norm_num
  simp only [N, hl]
  have hm : (0 : ℝ) < d - 1 := by linarith
  have e : ((d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2 = 1 / ((d : ℝ) - 1) := by field_simp
  rw [e]
  have e2 : (d : ℝ) * (2 * Real.log ((d : ℝ) - 1)) < d * ((d - 1) - 1 / (d - 1)) :=
    mul_lt_mul_of_pos_left h (by linarith)
  have e3 : (d : ℝ) * ((d - 1) - 1 / (d - 1)) = ((d : ℝ) - 1) ^ 2 + d - 2 - 1 / (d - 1) := by
    field_simp; ring
  linarith


lemma N_neg_small (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (h1 : 1 < t) (h2 : t ≤ (d : ℝ) - 1) :
    N d t < 0 := by
  have := N_anti d hd ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ h1
  rwa [N_one] at this

lemma exists_rm (d : ℕ) (hd : 3 ≤ d) :
    ∃ rm : ℝ, (d : ℝ) - 1 < rm ∧ rm < ((d : ℝ) - 1) ^ 2 ∧ N d rm = 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hab : (d : ℝ) - 1 ≤ ((d : ℝ) - 1) ^ 2 := by nlinarith
  have hc : ContinuousOn (N d) (Set.Icc ((d : ℝ) - 1) (((d : ℝ) - 1) ^ 2)) :=
    (continuousOn_N d).mono (fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1])
  obtain ⟨rm, hrm, h⟩ := intermediate_value_Ioo hab hc
    ⟨N_neg_small d hd _ (by linarith) le_rfl, N_sq_pos d hd⟩
  exact ⟨rm, hrm.1, hrm.2, h⟩

lemma N_neg (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (h1 : (d : ℝ) - 1 < rm) (h0 : N d rm = 0)
    (t : ℝ) (ht1 : 1 < t) (ht : t < rm) : N d t < 0 := by
  rcases le_or_gt t ((d : ℝ) - 1) with h | h
  · exact N_neg_small d hd t ht1 h
  · rw [← h0]
    exact N_mono d hd (Set.mem_Ici.mpr h.le) (Set.mem_Ici.mpr h1.le) ht

lemma N_pos (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (h1 : (d : ℝ) - 1 < rm) (h0 : N d rm = 0)
    (t : ℝ) (ht : rm < t) : 0 < N d t := by
  rw [← h0]
  exact N_mono d hd (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr (by linarith)) ht

lemma βd_struct (d : ℕ) (hd : 3 ≤ d) :
    ∃ rm : ℝ, 1 < rm ∧ rm < ((d : ℝ) - 1) ^ 2 ∧ StrictAntiOn (βd d) (Set.Ioc 1 rm) ∧
      StrictMonoOn (βd d) (Set.Ici rm) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨rm, h1, h2, h0⟩ := exists_rm d hd
  have hrm : 1 < rm := by linarith
  refine ⟨rm, hrm, h2, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact (continuousOn_βd d).mono (fun t ht => ht.1)
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_βd d t ht.1).deriv]
      exact div_neg_of_neg_of_pos (N_neg d hd rm h1 h0 t ht.1 ht.2)
        (by have := ht.1; positivity)
  · apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (continuousOn_βd d).mono (fun t ht => by
        simp only [Set.mem_Ici] at ht; simp only [Set.mem_Ioi]; linarith)
    · intro t ht
      rw [interior_Ici] at ht
      simp only [Set.mem_Ioi] at ht
      rw [(hasDerivAt_βd d t (by linarith)).deriv]
      have : 0 < t - 1 := by linarith
      exact div_pos (N_pos d hd rm h1 h0 t ht) (by positivity)

lemma βd_lt_d (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (h1 : 1 < t) (h2 : t ≤ (d : ℝ) - 1) :
    βd d t < d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h := two_log_lt t h1
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hs : 0 < t + d - 1 := by linarith
  have key : (t + d - 1) * Real.log t < d * (t - 1) := by
    have e1 : (t + d - 1) * (2 * Real.log t) < (t + d - 1) * (t - 1 / t) :=
      mul_lt_mul_of_pos_left h hs
    have e2 : (t + d - 1) * (t - 1 / t) ≤ 2 * (d * (t - 1)) := by
      have : (t + d - 1) * (t - 1 / t) = (t + d - 1) * (t - 1) * (t + 1) / t := by
        field_simp; ring
      rw [this, div_le_iff₀ ht0]
      nlinarith [mul_nonneg ht1.le (by linarith : (0:ℝ) ≤ d - 1 - t)]
    linarith
  unfold βd
  rw [div_mul_eq_mul_div, div_lt_iff₀ ht1]
  linarith

lemma βd_sq (d : ℕ) (hd : 3 ≤ d) : βd d (((d : ℝ) - 1) ^ 2) = βc d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold βd βc
  rw [Real.log_pow]
  have h1 : ((d : ℝ) - 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

lemma βd_unbdd (d : ℕ) (a β : ℝ) (ha : 1 < a) : ∃ R, a ≤ R ∧ β ≤ βd d R := by
  refine ⟨max a (Real.exp β), le_max_left _ _, ?_⟩
  set R := max a (Real.exp β) with hR
  have hR1 : 1 < R := lt_of_lt_of_le ha (le_max_left _ _)
  have hlog : β ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact le_max_right _ _
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR1.le
  have hq : 1 ≤ (R + d - 1) / (R - 1) := by
    rw [le_div_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  unfold βd
  nlinarith


/-! ### The free energy along the family `x_r` -/

noncomputable def Q (d : ℕ) (β r : ℝ) : ℝ :=
  β / 2 * ((r ^ 2 + ((d : ℝ) - 1)) / (r + d - 1) ^ 2) + Real.log (r + d - 1) -
    r * Real.log r / (r + d - 1)

lemma sum_xr (d : ℕ) (hd : 1 ≤ d) (g : ℝ → ℝ) (r : ℝ) :
    ∑ i : Fin d, g (xr d r i) = g (r / (r + d - 1)) + ((d : ℝ) - 1) * g (1 / (r + d - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : xr (n + 1) r 0 = r / (r + ((n + 1 : ℕ) : ℝ) - 1) := by simp [xr]
  have hs : ∀ i : Fin n, xr (n + 1) r i.succ = 1 / (r + ((n + 1 : ℕ) : ℝ) - 1) := by
    intro i; simp [xr]
  simp only [h0, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma Fβ_xr (d : ℕ) (hd : 1 ≤ d) (β r : ℝ) (hr : 0 < r) : Fβ β (xr d r) = Q d β r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < r + d - 1 := by linarith
  unfold Fβ entropy
  rw [sum_xr d hd (fun x => x ^ 2), sum_xr d hd Real.negMulLog]
  simp only [Real.negMulLog, Q]
  rw [Real.log_div hr.ne' hs.ne', one_div, Real.log_inv]
  field_simp
  ring

lemma xr_one (d : ℕ) : xr d 1 = unif d := by
  funext i; simp [xr, unif]

lemma xr_mem (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 1 ≤ r) : xr d r ∈ orderedSimplex d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < r + d - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [xr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; have : (i : ℕ) ≤ j := hij; omega
    · exact div_le_div_of_nonneg_right hr hs.le
    · exact le_rfl
  · intro i; simp only [xr]; split_ifs <;> positivity
  · have := sum_xr d hd id r
    simp only [id] at this
    rw [this]; field_simp; ring

lemma xr_zero (d : ℕ) (hd : 1 ≤ d) (r : ℝ) : xr d r ⟨0, by omega⟩ = r / (r + d - 1) := by
  simp [xr]

lemma hasDerivAt_Q (d : ℕ) (hd : 1 ≤ d) (β r : ℝ) (hr : 0 < r) :
    HasDerivAt (Q d β) (((d : ℝ) - 1) * (β * (r - 1) - (r + d - 1) * Real.log r) /
      (r + d - 1) ^ 3) r := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < r + d - 1 := by linarith
  have hS : HasDerivAt (fun t : ℝ => t + d - 1) 1 r := by
    simpa using ((hasDerivAt_id r).add_const ((d : ℝ) - 1))
  have hA : HasDerivAt (fun t : ℝ => t ^ 2 + ((d : ℝ) - 1)) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const ((d : ℝ) - 1))
  have hq := (hA.div (hS.pow 2) (pow_pos hs 2).ne').const_mul (β / 2)
  have hl := hS.log hs.ne'
  have hm := ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).div hS hs.ne'
  have e : Q d β = fun t => β / 2 * ((t ^ 2 + ((d : ℝ) - 1)) / (t + d - 1) ^ 2) +
      Real.log (t + d - 1) - id t * Real.log t / (t + d - 1) := by
    funext t; simp only [Q, id]
  rw [e]
  refine ((hq.add hl).sub hm).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

lemma Q_cont (d : ℕ) (hd : 1 ≤ d) (β a b : ℝ) (ha : 0 < a) :
    ContinuousOn (Q d β) (Set.Icc a b) := fun t ht =>
  (hasDerivAt_Q d hd β t (by linarith [ht.1])).continuousAt.continuousWithinAt

lemma Q_mono (d : ℕ) (hd : 2 ≤ d) (β a b : ℝ) (ha : 1 ≤ a) (hab : a < b)
    (h : ∀ t, a < t → t < b → βd d t < β) : Q d β a < Q d β b := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (Q_cont d (by omega) β a b (by linarith))
    ?_ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  intro t ht
  rw [interior_Icc] at ht
  have ht1 : 1 < t := by linarith [ht.1]
  rw [(hasDerivAt_Q d (by omega) β t (by linarith)).deriv]
  have hb := h t ht.1 ht.2
  unfold βd at hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hb
  apply div_pos _ (pow_pos (by linarith) 3)
  exact mul_pos (by linarith) (by linarith)

lemma Q_anti (d : ℕ) (hd : 2 ≤ d) (β a b : ℝ) (ha : 1 ≤ a) (hab : a < b)
    (h : ∀ t, a < t → t < b → β < βd d t) : Q d β b < Q d β a := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (Q_cont d (by omega) β a b (by linarith))
    ?_ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  intro t ht
  rw [interior_Icc] at ht
  have ht1 : 1 < t := by linarith [ht.1]
  rw [(hasDerivAt_Q d (by omega) β t (by linarith)).deriv]
  have hb := h t ht.1 ht.2
  unfold βd at hb
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at hb
  apply div_neg_of_neg_of_pos _ (pow_pos (by linarith) 3)
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

lemma Q_beta (d : ℕ) (hd : 2 ≤ d) (β β' r : ℝ) (hβ : β' < β) (hr : 1 < r) :
    Q d β' r - Q d β' 1 < Q d β r - Q d β 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < r + d - 1 := by linarith
  have e : (Q d β r - Q d β 1) - (Q d β' r - Q d β' 1) =
      (β - β') / 2 * (((d : ℝ) - 1) * (r - 1) ^ 2 / (d * (r + d - 1) ^ 2)) := by
    simp only [Q]
    have : (1 : ℝ) + d - 1 = d := by ring
    rw [this]
    have h0 : (d : ℝ) ≠ 0 := by linarith
    have h1 : r + d - 1 ≠ 0 := hs.ne'
    simp only [Real.log_one, mul_zero, zero_div, sub_zero]
    field_simp
    ring
  have hs2 : 0 < (r + d - 1) ^ 2 := by positivity
  have : 0 < (β - β') / 2 * (((d : ℝ) - 1) * (r - 1) ^ 2 / (d * (r + d - 1) ^ 2)) := by
    have : 0 < r - 1 := by linarith
    have : 0 < (d : ℝ) - 1 := by linarith
    have : 0 < β - β' := by linarith
    positivity
  linarith

lemma Q_zero (d : ℕ) (hd : 3 ≤ d) : Q d (βc d) (((d : ℝ) - 1) ^ 2) = Q d (βc d) 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [Q, βc]
  have e1 : ((d : ℝ) - 1) ^ 2 + d - 1 = d * (d - 1) := by ring
  have e2 : (1 : ℝ) + d - 1 = d := by ring
  rw [e1, e2, Real.log_pow, Real.log_mul (by positivity) (by linarith), Real.log_one]
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (d : ℝ) ≠ 0 := by linarith
  field_simp
  ring


/-! ### Maximizers -/

lemma orderedSimplex_compact (d : ℕ) : IsCompact (orderedSimplex d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : orderedSimplex d = (⋂ i : Fin d, ⋂ j : Fin d, {x : Fin d → ℝ | i ≤ j → x j ≤ x i}) ∩
        ((⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1}) := by
      ext x
      simp only [orderedSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 hij, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 i j hij, h2, h3⟩
    rw [h1]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_) ?_)
    · have : {x : Fin d → ℝ | i ≤ j → x j ≤ x i} =
          if i ≤ j then {x | x j ≤ x i} else Set.univ := by
        split_ifs with h <;> ext x <;> simp [h]
      rw [this]; split_ifs
      · exact isClosed_le (continuous_apply j) (continuous_apply i)
      · exact isClosed_univ
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨-, hnn, hs⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have := Finset.single_le_sum (f := x) (fun j _ => hnn j) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]; linarith

lemma unif_mem (d : ℕ) (hd : 1 ≤ d) : unif d ∈ orderedSimplex d := by
  rw [← xr_one]; exact xr_mem d hd 1 le_rfl

lemma F_unif (d : ℕ) (hd : 1 ≤ d) (β : ℝ) : Fβ β (unif d) = Q d β 1 := by
  rw [← xr_one]; exact Fβ_xr d hd β 1 one_pos

lemma exists_global (d : ℕ) (hd : 1 ≤ d) (β : ℝ) : ∃ m, m ∈ globalMaxSet d β := by
  have hcont : ContinuousOn (Fβ β) (orderedSimplex d) := by
    apply Continuous.continuousOn
    unfold Fβ entropy
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).add
      (continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i))
  obtain ⟨m, hm, hmax⟩ :=
    (orderedSimplex_compact d).exists_isMaxOn ⟨_, unif_mem d hd⟩ hcont
  exact ⟨m, hm, fun y hy => hmax hy⟩

lemma global_local {d : ℕ} {β : ℝ} {x : Fin d → ℝ} (hx : x ∈ globalMaxSet d β) :
    x ∈ localMaxSet d β :=
  ⟨hx.1, IsMaxOn.localize (fun y hy => hx.2 y hy)⟩

lemma classify (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Fin d → ℝ)
    (hx : x ∈ localMaxSet d β) : x = unif d ∨ ∃ r, 1 < r ∧ βd d r = β ∧ x = xr d r := by
  by_cases hu : x = unif d
  · exact Or.inl hu
  · obtain ⟨r, hr, hb, hx⟩ := corollary_C_7 d (by omega) β hβ x hx hu
    exact Or.inr ⟨r, hr, hb.symm, hx⟩

/-- A point dominating `u` and all the critical `x_r` is a global maximizer. -/
lemma global_of_dom (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) (y0 : Fin d → ℝ)
    (hy0 : y0 ∈ orderedSimplex d) (hu : Q d β 1 ≤ Fβ β y0)
    (h : ∀ r, 1 < r → βd d r = β → Q d β r ≤ Fβ β y0) : y0 ∈ globalMaxSet d β := by
  obtain ⟨m, hm⟩ := exists_global d (by omega) β
  refine ⟨hy0, fun y hy => (hm.2 y hy).trans ?_⟩
  rcases classify d hd β hβ m (global_local hm) with h1 | ⟨r, hr, hb, h1⟩
  · rw [h1, F_unif d (by omega)]; exact hu
  · rw [h1, Fβ_xr d (by omega) β r (by linarith)]; exact h r hr hb

/-- Structure of `βd`. -/
def IsRm (d : ℕ) (rm : ℝ) : Prop :=
  1 < rm ∧ rm < ((d : ℝ) - 1) ^ 2 ∧ StrictAntiOn (βd d) (Set.Ioc 1 rm) ∧
    StrictMonoOn (βd d) (Set.Ici rm)

lemma below (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) (β r : ℝ) (hr : 1 < r)
    (hroot : βd d r = β) (hrm : r < ((d : ℝ) - 1) ^ 2) : Q d β r < Q d β 1 := by
  obtain ⟨h1, h2, hA, hM⟩ := H
  rcases le_or_gt r rm with h | h
  · refine Q_anti d (by omega) β 1 r le_rfl hr (fun t ht1 ht2 => ?_)
    rw [← hroot]
    exact hA ⟨ht1, by linarith⟩ ⟨hr, h⟩ ht2
  · set m : ℝ := ((d : ℝ) - 1) ^ 2 with hm
    have hm1 : 1 < m := by linarith
    have hβ : β < βc d := by
      rw [← hroot, ← βd_sq d hd]
      exact hM (Set.mem_Ici.mpr h.le) (Set.mem_Ici.mpr (by linarith)) hrm
    have e1 := Q_beta d (by omega) (βc d) β r hβ hr
    have e2 : Q d (βc d) r < Q d (βc d) m := by
      refine Q_mono d (by omega) _ r m hr.le hrm (fun t ht1 ht2 => ?_)
      rw [← βd_sq d hd]
      exact hM (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht2
    have e3 := Q_zero d hd
    rw [← hm] at e3
    linarith

lemma root_ge (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) (r : ℝ)
    (hr : ((d : ℝ) - 1) ^ 2 ≤ r) : βc d ≤ βd d r := by
  obtain ⟨h1, h2, hA, hM⟩ := H
  rw [← βd_sq d hd]
  exact hM.monotoneOn (Set.mem_Ici.mpr h2.le) (Set.mem_Ici.mpr (by linarith)) hr


lemma βc_pos (d : ℕ) (hd : 3 ≤ d) : 0 < βc d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold βc
  have : 0 < Real.log ((d : ℝ) - 1) := Real.log_pos (by linarith)
  have : (0 : ℝ) < 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) := div_pos (by linarith) (by linarith)
  positivity

lemma part1 (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) (β : ℝ) (hβ : 0 < β)
    (hβc : β < βc d) : globalMaxSet d β = {unif d} := by
  have hroot : ∀ r, 1 < r → βd d r = β → Q d β r < Q d β 1 := by
    intro r hr hb
    refine below d hd rm H β r hr hb ?_
    by_contra h
    have := root_ge d hd rm H r (not_lt.mp h)
    linarith
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases classify d hd β hβ x (global_local hx) with h | ⟨r, hr, hb, h⟩
    · exact h
    · exfalso
      have := hx.2 _ (unif_mem d (by omega))
      rw [F_unif d (by omega), h, Fβ_xr d (by omega) β r (by linarith)] at this
      linarith [hroot r hr hb]
  · rintro rfl
    refine global_of_dom d hd β hβ _ (unif_mem d (by omega)) ?_ (fun r hr hb => ?_)
    · rw [F_unif d (by omega)]
    · rw [F_unif d (by omega)]; exact (hroot r hr hb).le

lemma unif_ne_xc (d : ℕ) (hd : 3 ≤ d) : unif d ≠ xc d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  intro h
  have := congrFun h ⟨0, by omega⟩
  rw [xc, xr_zero d (by omega)] at this
  simp only [unif] at this
  have e : ((d : ℝ) - 1) ^ 2 + d - 1 = d * (d - 1) := by ring
  rw [e] at this
  field_simp at this
  nlinarith

lemma part2 (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) :
    globalMaxSet d (βc d) = {unif d, xc d} := by
  have hβ := βc_pos d hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : (1 : ℝ) < ((d : ℝ) - 1) ^ 2 := by nlinarith
  have hroot : ∀ r, 1 < r → βd d r = βc d → r = ((d : ℝ) - 1) ^ 2 ∨ Q d (βc d) r < Q d (βc d) 1 := by
    intro r hr hb
    rcases lt_or_ge r (((d : ℝ) - 1) ^ 2) with h | h
    · exact Or.inr (below d hd rm H _ r hr hb h)
    · left
      obtain ⟨h1, h2, hA, hM⟩ := H
      refine hM.injOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr h2.le) ?_
      rw [hb, βd_sq d hd]
  have hdom : ∀ r, 1 < r → βd d r = βc d → Q d (βc d) r ≤ Q d (βc d) 1 := by
    intro r hr hb
    rcases hroot r hr hb with h | h
    · rw [h, Q_zero d hd]
    · exact h.le
  have hxc : Fβ (βc d) (xc d) = Q d (βc d) 1 := by
    rw [xc, Fβ_xr d (by omega) _ _ (by linarith), Q_zero d hd]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases classify d hd _ hβ x (global_local hx) with h | ⟨r, hr, hb, h⟩
    · exact Or.inl h
    · rcases hroot r hr hb with h' | h'
      · right; rw [h, h', xc]
      · exfalso
        have := hx.2 _ (unif_mem d (by omega))
        rw [F_unif d (by omega), h, Fβ_xr d (by omega) _ r (by linarith)] at this
        linarith
  · rintro (rfl | rfl)
    · refine global_of_dom d hd _ hβ _ (unif_mem d (by omega)) ?_ (fun r hr hb => ?_)
      · rw [F_unif d (by omega)]
      · rw [F_unif d (by omega)]; exact hdom r hr hb
    · refine global_of_dom d hd _ hβ _ (xr_mem d (by omega) _ hm1.le) ?_ (fun r hr hb => ?_)
      · rw [hxc]
      · rw [hxc]; exact hdom r hr hb


lemma xr_continuousAt (d : ℕ) (hd : 1 ≤ d) : ContinuousAt (xr d) 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : ContinuousAt (fun r : ℝ => r + d - 1) 1 :=
    (continuousAt_id.add continuousAt_const).sub continuousAt_const
  have hne : (1 : ℝ) + d - 1 ≠ 0 := by linarith
  rw [continuousAt_pi]
  intro i
  simp only [xr]
  split_ifs
  · exact continuousAt_id.div hden hne
  · exact continuousAt_const.div hden hne

lemma unif_not_localMax (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : (d : ℝ) ≤ β) :
    ¬ IsLocalMaxOn (Fβ β) (orderedSimplex d) (unif d) := by
  intro h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have htend : Tendsto (xr d) (𝓝[>] 1) (𝓝[orderedSimplex d] (unif d)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (xr d) (𝓝[>] 1) (𝓝 (xr d 1)) :=
        (xr_continuousAt d (by omega)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [xr_one] at this
    · filter_upwards [self_mem_nhdsWithin] with r hr using xr_mem d (by omega) r (le_of_lt hr)
  have h1 := htend.eventually h
  have h2 : ∀ᶠ r in 𝓝[>] (1 : ℝ), Fβ β (unif d) < Fβ β (xr d r) := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < d - 1 by linarith)] with r hr
    rw [F_unif d (by omega), Fβ_xr d (by omega) β r (by linarith [hr.1])]
    refine Q_mono d (by omega) β 1 r le_rfl hr.1 (fun t ht1 ht2 => ?_)
    exact (βd_lt_d d hd t ht1 (by linarith [hr.2])).trans_le hβ
  obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
  linarith

lemma part3 (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) (β : ℝ) (hβ : βc d < β) :
    ∃ r : ℝ, ((d : ℝ) - 1) ^ 2 < r ∧ βd d r = β ∧ (∀ r' : ℝ, 1 < r' → βd d r' = β → r' ≤ r) ∧
      globalMaxSet d β = {xr d r} ∧ ((d : ℝ) ≤ β → localMaxSet d β = {xr d r}) := by
  have hβpos : 0 < β := (βc_pos d hd).trans hβ
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h1, h2, hA, hM⟩ := H
  set m : ℝ := ((d : ℝ) - 1) ^ 2 with hm
  have hm1 : 1 < m := by linarith
  obtain ⟨R, hR, hRβ⟩ := βd_unbdd d m β hm1
  have hcont : ContinuousOn (βd d) (Set.Icc m R) :=
    (continuousOn_βd d).mono (fun t ht => lt_of_lt_of_le hm1 ht.1)
  obtain ⟨r2, hr2, hb2⟩ := intermediate_value_Icc hR hcont
    ⟨by rw [hm, βd_sq d hd]; exact hβ.le, hRβ⟩
  have hmr : m < r2 := lt_of_le_of_ne hr2.1 (fun h => by
    rw [← h, hm, βd_sq d hd] at hb2; linarith)
  have hother : ∀ r', 1 < r' → βd d r' = β → r' ≠ r2 → r' < rm := by
    intro r' hr' hb' hne
    by_contra h
    exact hne (hM.injOn (Set.mem_Ici.mpr (not_lt.mp h)) (Set.mem_Ici.mpr (by linarith))
      (hb'.trans hb2.symm))
  have hQ2 : Q d β 1 < Q d β r2 := by
    have e1 := Q_beta d (by omega) β (βc d) m hβ hm1
    have e2 := Q_zero d hd
    rw [← hm] at e2
    have e3 : Q d β m < Q d β r2 := Q_mono d (by omega) β m r2 hm1.le hmr (fun t ht1 ht2 => by
      rw [← hb2]
      exact hM (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht2)
    linarith
  have hQo : ∀ r', 1 < r' → βd d r' = β → r' ≠ r2 → Q d β r' < Q d β 1 := by
    intro r' hr' hb' hne
    have := hother r' hr' hb' hne
    refine Q_anti d (by omega) β 1 r' le_rfl hr' (fun t ht1 ht2 => ?_)
    rw [← hb']
    exact hA ⟨ht1, by linarith⟩ ⟨hr', this.le⟩ ht2
  have hG : globalMaxSet d β = {xr d r2} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxu := hx.2 _ (unif_mem d (by omega))
      rcases classify d hd β hβpos x (global_local hx) with h | ⟨r, hr, hb, h⟩
      · exfalso
        have := hx.2 _ (xr_mem d (by omega) r2 (by linarith))
        rw [h, F_unif d (by omega), Fβ_xr d (by omega) β r2 (by linarith)] at this
        linarith
      · by_cases hne : r = r2
        · rw [h, hne]
        · exfalso
          rw [F_unif d (by omega), h, Fβ_xr d (by omega) β r (by linarith)] at hxu
          linarith [hQo r hr hb hne]
    · rintro rfl
      refine global_of_dom d hd β hβpos _ (xr_mem d (by omega) r2 (by linarith)) ?_
        (fun r hr hb => ?_)
      · rw [Fβ_xr d (by omega) β r2 (by linarith)]; exact hQ2.le
      · rw [Fβ_xr d (by omega) β r2 (by linarith)]
        by_cases hne : r = r2
        · rw [hne]
        · linarith [hQo r hr hb hne]
  refine ⟨r2, hmr, hb2, ?_, hG, ?_⟩
  · intro r' hr' hb'
    by_cases hne : r' = r2
    · exact hne.le
    · linarith [hother r' hr' hb' hne]
  · intro hdβ
    have huniq : ∀ r', 1 < r' → βd d r' = β → r' = r2 := by
      intro r' hr' hb'
      by_contra hne
      have hlt := hother r' hr' hb' hne
      have ht1 : 1 < min ((1 + r') / 2) ((d : ℝ) - 1) := lt_min (by linarith) (by linarith)
      have ht2 : min ((1 + r') / 2) ((d : ℝ) - 1) < r' :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have e1 := βd_lt_d d hd _ ht1 (min_le_right _ _)
      have e2 := hA ⟨ht1, by linarith⟩ ⟨hr', hlt.le⟩ ht2
      linarith
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases classify d hd β hβpos x hx with h | ⟨r, hr, hb, h⟩
      · exfalso
        rw [h] at hx
        exact unif_not_localMax d hd β hdβ hx.2
      · rw [h, huniq r hr hb]
    · rintro rfl
      exact global_local (by rw [hG]; exact Set.mem_singleton _)

lemma close_lemma (d : ℕ) (hd : 3 ≤ d) (ε r : ℝ) (h1 : ((d : ℝ) - 1) ^ 2 < r)
    (h2 : r < ((d : ℝ) - 1) ^ 2 + ε) : |r / (r + d - 1) - ((d : ℝ) - 1) / d| < ε := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 < r := by nlinarith
  have hs : 0 < r + d - 1 := by linarith
  have e : r / (r + d - 1) - ((d : ℝ) - 1) / d = (r - ((d : ℝ) - 1) ^ 2) / (d * (r + d - 1)) := by
    field_simp; ring
  rw [e]
  have hp : 0 < r - ((d : ℝ) - 1) ^ 2 := by linarith
  have hD : 1 ≤ (d : ℝ) * (r + d - 1) := by nlinarith
  rw [abs_of_pos (div_pos hp (by linarith))]
  calc (r - ((d : ℝ) - 1) ^ 2) / (d * (r + d - 1)) ≤ r - ((d : ℝ) - 1) ^ 2 :=
        div_le_self hp.le hD
    _ < ε := by linarith

lemma part4 (d : ℕ) (hd : 3 ≤ d) (rm : ℝ) (H : IsRm d rm) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, βc d < β → β < βc d + δ →
      ∀ x ∈ globalMaxSet d β, |x ⟨0, by omega⟩ - ((d : ℝ) - 1) / d| < ε := by
  have hM := H.2.2.2
  have h2 := H.2.1
  set m : ℝ := ((d : ℝ) - 1) ^ 2 with hm
  have hδ : βc d < βd d (m + ε) := by
    rw [← βd_sq d hd, ← hm]
    exact hM (Set.mem_Ici.mpr h2.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  refine ⟨βd d (m + ε) - βc d, by linarith, fun β hβ1 hβ2 x hx => ?_⟩
  obtain ⟨r2, hmr, hb2, -, hG, -⟩ := part3 d hd rm H β hβ1
  rw [hG] at hx
  rw [Set.mem_singleton_iff.mp hx, xr_zero d (by omega)]
  have hrR : r2 < m + ε := by
    by_contra h
    have := hM.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (not_lt.mp h)
    linarith
  exact close_lemma d hd ε r2 hmr hrR

end T37Aux

open MFInterchange T37Aux

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    (∀ β : ℝ, 0 < β → β < βc d → globalMaxSet d β = {unif d}) ∧
    (globalMaxSet d (βc d) = {unif d, xc d} ∧ unif d ≠ xc d) ∧
    (∀ β : ℝ, βc d < β → ∃ r : ℝ, 1 < r ∧ βd d r = β ∧ (∀ r' : ℝ, 1 < r' → βd d r' = β → r' ≤ r) ∧
      globalMaxSet d β = {xr d r} ∧ ((d : ℝ) ≤ β → localMaxSet d β = {xr d r})) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, βc d < β → β < βc d + δ →
      ∀ x ∈ globalMaxSet d β, |x ⟨0, by omega⟩ - ((d : ℝ) - 1) / d| < ε) := by
  obtain ⟨rm, H⟩ := βd_struct d hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨fun β hβ hβc => part1 d hd rm H β hβ hβc, ⟨part2 d hd rm H, unif_ne_xc d hd⟩,
    fun β hβ => ?_, fun ε hε => part4 d hd rm H ε hε⟩
  obtain ⟨r, hr, h⟩ := part3 d hd rm H β hβ
  exact ⟨r, by nlinarith, h⟩
