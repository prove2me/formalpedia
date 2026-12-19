-- Prove2me | solution 1 for Gadjev2026Hardy.thm_explicit
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T06:59:14.306547+00:00
-- url     : https://prove2.me/submissions/4b388ccc-997a-46b4-9d9b-043c6d727c03

import Theorems.hex_94.hex_80.Thm_Gadjev2026Hardy_lem22
import Theorems.hex_65.hex_c9.Thm_Gadjev2026Hardy_partial_sum_aStar
import Theorems.hex_30.hex_a7.Thm_Gadjev2026Hardy_fStar_pos
import Theorems.hex_08.hex_b8.Thm_Gadjev2026Hardy_hasDerivAt_antideriv

open Gadjev2026Hardy Finset Real Filter

namespace HardyProfile
noncomputable section

variable {p b α δ x : ℝ} {k n : ℕ}

private def F (p α x : ℝ) :=
  conjExp p * x ^ (1 / conjExp p) * Real.sin (α * Real.log x)

private def G (p α x : ℝ) := fStar p α x ^ (p - 1)

private def C (p α δ : ℝ) :=
  conjExp p ^ p / (1 + (p * conjExp p + δ) * α ^ 2)

private lemma qpos (hp : 2 < p) : 0 < conjExp p :=
  div_pos (by linarith) (by linarith)

private lemma profile_end (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α) :
    G p α b = 0 := by
  have ha : 0 < α := lt_trans (div_pos pi_pos (mul_pos (by norm_num) (log_pos hb))) hα.1
  have h := hα.2.2
  rw [tan_eq_sin_div_cos] at h
  have hc : cos (α * log b) ≠ 0 := by
    intro he
    rw [he, div_zero, zero_add] at h
    exact (mul_pos ha (qpos hp)).ne' h
  have ez : α * conjExp p * cos (α * log b) + sin (α * log b) = 0 := by
    field_simp at h
    linarith
  unfold G fStar
  rw [ez, mul_zero, zero_rpow (by linarith : p-1 ≠ 0)]

private lemma dF (hp : 2 < p) (hx : 1 ≤ x) :
    HasDerivAt (F p α) (fStar p α x) x := hasDerivAt_antideriv (by linarith) (by linarith)

private lemma dG (hp : 2 < p) (hx : 1 ≤ x) :
    DifferentiableAt ℝ (G p α) x := by
  have hx0 : 0 < x := by linarith
  have h : DifferentiableAt ℝ (fStar p α) x := by
    unfold fStar
    fun_prop (disch := positivity)
  exact h.rpow_const (Or.inr (by linarith))

private lemma inc (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α) :
    MonotoneOn (F p α) (Set.Icc 1 b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 1 b)
    (fun x hx => (dF hp hx.1).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (dF hp hx.1.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(dF (α := α) hp hx.1.le).deriv]
    exact (fStar_pos hp hb hα hx.1.le hx.2).le

private lemma F_nonneg (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hl : 1 ≤ x) (hu : x ≤ b) : 0 ≤ F p α x := by
  have h := inc hp hb hα (show (1:ℝ) ∈ Set.Icc 1 b from ⟨le_rfl,hb.le⟩) ⟨hl,hu⟩ hl
  simpa [F] using h

private lemma sample (hp : 2 < p) (hk : 1 ≤ k) :
    ∃ z ∈ Set.Ioo (k:ℝ) ((k:ℝ)+1), fStar p α z = aStar p α k := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (F p α) (fStar p α)
    (show (k:ℝ) < k+1 by linarith)
    (fun x hx => (dF hp (hk1.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => dF hp (hk1.trans hx.1.le))
  refine ⟨z,hz,?_⟩
  rw [he, add_sub_cancel_left, div_one]
  cases k with
  | zero => omega
  | succ k =>
    unfold F
    rw [← partial_sum_aStar (by linarith : 1 < p), sum_Icc_succ_top (by omega), Nat.cast_succ,
      ← partial_sum_aStar (by linarith : 1 < p), add_sub_cancel_left]


private lemma derivative_bound (hp : 2 < p) (hδ : 0 < δ) (hδ' : δ < 1)
    (hb : 1 < b) (hb' : bZero p δ < b) (hα : IsAlphaRoot p b α)
    (hl : 1 ≤ x) (hu : x ≤ b) :
    -(C p α δ * deriv (G p α) x) ≤ F p α x ^ (p-1) / x ^ p := by
  let q := conjExp p
  have hp0 : 0 < p := by linarith
  have hq : 0 < q := qpos hp
  have hx : 0 < x := by linarith
  have hq1 : p / q = p-1 := by
    unfold q conjExp
    have : 0 < p-1 := by linarith
    field_simp
  have hs : 0 ≤ sin (α * log x) := by
    have h := F_nonneg hp hb hα hl hu
    exact nonneg_of_mul_nonneg_right h (mul_pos hq (rpow_pos_of_pos hx _))
  have h := lem22 hp hδ hδ' hb' hα hl hu
  rw [hq1] at h
  have e : (1 / q)*(p-1) + (1 + 1 / q) = p := by
    linear_combination hq1
  have ex : x ^ p = (x^(1/q))^(p-1) * x^(1+1/q) := by
    rw [← rpow_mul hx.le, ← rpow_add hx, e]
  have eq : q ^ p = q^(p-1) * q := by
    simpa only [sub_add_cancel] using rpow_add_one hq.ne' (p-1)
  unfold C F G
  change -(q^p / (1 + (p*q+δ)*α^2) * _) ≤ (q*x^(1/q)*_)^(p-1) / x^p
  rw [mul_rpow (by positivity) hs, mul_rpow hq.le (by positivity), ex, eq]
  have h1 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ q^(p-1) * (x^(1/q))^(p-1) by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ h1
  dsimp only [q]
  exact le_of_eq (by ring)


private def T (p α k : ℝ) := F p α (k+1) ^ (p-1) / k ^ p

/-- On each unit interval T bounds the decrease of C G. -/
private lemma cell (hp : 2 < p) (hδ : 0 < δ) (hδ' : δ < 1)
    (hb : 1 < b) (hb' : bZero p δ < b) (hα : IsAlphaRoot p b α)
    {u z : ℝ} (hu : 1 ≤ u) (hv : u+1 ≤ b) (hz : u ≤ z) (hz' : z < u+1) :
    C p α δ * G p α z ≤ T p α u + C p α δ * G p α (u+1) := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (G p α) hz'
    (fun x hx => (dG hp (hu.trans (hz.trans hx.1))).continuousAt.continuousWithinAt)
    (fun x hx => (dG hp (hu.trans (hz.trans hx.1.le))).differentiableWithinAt)
  have hl := hu.trans (hz.trans hx.1.le)
  have hh := hx.2.le.trans hv
  have hn := F_nonneg hp hb hα hl hh
  have hu0 : 0 < u := by linarith
  have hm := inc hp hb hα ⟨hl,hh⟩ ⟨by linarith,hv⟩ hx.2.le
  have ht : 0 ≤ T p α u := div_nonneg (rpow_nonneg (hn.trans hm) _) (by positivity)
  have h : -(C p α δ * deriv (G p α) x) ≤ T p α u :=
    (derivative_bound hp hδ hδ' hb hb' hα hl hh).trans
      (div_le_div₀ (rpow_nonneg (hn.trans hm) _) (rpow_le_rpow hn hm (by linarith))
        (rpow_pos_of_pos hu0 _) (rpow_le_rpow hu0.le (hz.trans hx.1.le) (by linarith)))
  rw [he, ← mul_div_assoc, ← neg_div, div_le_iff₀ (by linarith)] at h
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hz)]

private lemma term (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hk : 1 ≤ k) (hkb : (k:ℝ)+1 ≤ b) :
    T p α k * F p α (k+1) = ((1/(k:ℝ)) * ∑ j ∈ Icc 1 k, aStar p α j) ^ p := by
  have hx := F_nonneg hp hb hα (show 1 ≤ (k:ℝ)+1 by simp) hkb
  have e : F p α (k+1) ^ (p-1) * F p α (k+1) = F p α (k+1) ^ p := by
    simpa only [sub_add_cancel, rpow_one] using (rpow_add_of_nonneg hx
      (show 0 ≤ p-1 by linarith) (show (0:ℝ) ≤ 1 by norm_num)).symm
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [T, div_mul_eq_mul_div, e, partial_sum_aStar (by linarith : 1 < p),
    one_div, inv_mul_eq_div]
  exact (div_rpow hx hk0.le p).symm


private lemma apos (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hk : 1 ≤ k) (hkb : (k:ℝ)+1 ≤ b) : 0 < aStar p α k := by
  obtain ⟨z,hz,he⟩ := sample (α := α) hp hk
  rw [← he]
  exact fStar_pos hp hb hα ((show 1 ≤ (k:ℝ) by exact_mod_cast hk).trans hz.1.le) (hz.2.trans_le hkb)

private lemma F_step (hp : 2 < p) (α : ℝ) (k : ℕ) :
    F p α ((k:ℝ)+1) + aStar p α (k+1) = F p α ((↑(k+1 : ℕ):ℝ)+1) := by
  unfold F
  rw [← partial_sum_aStar (by linarith : 1 < p), ← partial_sum_aStar (by linarith : 1 < p),
    sum_Icc_succ_top (by omega)]

private lemma accumulated (hp : 2 < p) (hδ : 0 < δ) (hδ' : δ < 1)
    (hb : 1 < b) (hb' : bZero p δ < b) (hα : IsAlphaRoot p b α)
    (hkb : (k:ℝ)+1 ≤ b) :
    C p α δ * powSum p k (aStar p α) ≤ hardyLHS p k (aStar p α) +
      C p α δ * G p α (k+1) * F p α (k+1) := by
  induction k with
  | zero => simp [powSum, hardyLHS, F]
  | succ k ih =>
    have hk : 1 ≤ (↑(k+1 : ℕ):ℝ) := by simp
    have hu : (k:ℝ)+1 ≤ b := by push_cast at hkb; linarith
    have ha := apos hp hb hα (by omega) hkb
    have hf := F_nonneg hp hb hα (show 1 ≤ (k:ℝ)+1 by simp) hu
    have h1 := mul_le_mul_of_nonneg_right (cell hp hδ hδ' hb hb' hα hk hkb le_rfl (by linarith)) hf
    obtain ⟨z,hz,he⟩ := sample (α := α) hp (show 1 ≤ k+1 by omega)
    have h2 := mul_le_mul_of_nonneg_right (cell hp hδ hδ' hb hb' hα hk hkb hz.1.le hz.2) ha.le
    rw [G, he, mul_assoc, ← rpow_add_one ha.ne', sub_add_cancel] at h2
    have et := term hp hb hα (by omega) hkb
    have es := F_step hp α k
    unfold hardyLHS powSum at ih ⊢
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    rw [Nat.cast_succ] at h1
    rw [Nat.cast_succ] at h2 es et ⊢
    rw [← es] at et ⊢
    linarith only [ih hu, h1, h2, et]


private def loss (p δ : ℝ) := conjExp p ^ p * (p * conjExp p + δ) * π^2

private lemma pow_sum_nonneg (hp : 2 < p) (hb : 1 < (n:ℝ)+1) (hα : IsAlphaRoot p ((n:ℝ)+1) α) :
    0 ≤ powSum p n (aStar p α) := by
  refine sum_nonneg fun k hk => rpow_nonneg (apos hp hb hα (mem_Icc.mp hk).1 ?_).le p
  exact add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp hk).2) 1

private lemma test_bound (hp : 2 < p) (hδ : 0 < δ) (hδ' : δ < 1)
    (hn : 2 ≤ n) (hb' : bZero p δ < (n:ℝ)+1) (hα : IsAlphaRoot p ((n:ℝ)+1) α) :
    (conjExp p ^ p - loss p δ / (log n)^2) * powSum p n (aStar p α) ≤
      hardyLHS p n (aStar p α) := by
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hb : 1 < (n:ℝ)+1 := by linarith
  have h := accumulated hp hδ hδ' hb hb' hα (k := n) le_rfl
  rw [profile_end hp hb hα, mul_zero, zero_mul, add_zero] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (pow_sum_nonneg hp hb hα)
  have hq := qpos hp
  have hp0 : 0 < p := by linarith
  have ha : 0 < α := lt_trans (div_pos pi_pos (mul_pos (by norm_num) (log_pos hb))) hα.1
  have hu := hα.2.1.le.trans (div_le_div_of_nonneg_left pi_pos.le (log_pos hn1)
    (log_le_log (by linarith) (by linarith)))
  have he := pow_le_pow_left₀ ha.le hu 2
  rw [div_pow] at he
  let q := conjExp p
  let v := (p*q+δ)*α^2
  have hv : 0 ≤ v := by unfold v q; positivity
  have hd : q^p * v ≤ loss p δ / (log n)^2 := by
    unfold v loss q
    rw [← mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ q^p - q^p*v := sub_le_sub_left hd _
    _ ≤ q^p/(1+v) := by
      rw [le_div_iff₀ (by positivity)]
      have hq' := rpow_nonneg hq.le p
      change 0 ≤ q^p at hq'
      nlinarith [mul_nonneg hq' (sq_nonneg v)]


end
end HardyProfile

open HardyProfile

theorem solution {p : ℝ} (hp : 2 < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, IsAlphaRoot p ((n : ℝ) + 1) α →
      (conjExp p ^ p - c₁ / Real.log n ^ 2) * powSum p n (aStar p α) ≤
        hardyLHS p n (aStar p α) := by
  let δ : ℝ := 1/2
  have hd : 0 < δ := by norm_num [δ]
  have hq := qpos hp
  have hp0 : 0 < p := by linarith
  let c := max (loss p δ) (conjExp p ^ p * (log (bZero p δ))^2)
  have hc : 0 < loss p δ := by unfold loss; positivity
  refine ⟨c, hc.trans_le (le_max_left _ _), ?_⟩
  intro n hn α hα
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hb : 1 < (n:ℝ)+1 := by linarith
  have hl := log_pos hn1
  have hS := pow_sum_nonneg hp hb hα
  by_cases e : bZero p δ < (n:ℝ)+1
  · apply le_trans _ (test_bound hp hd (by norm_num [δ]) hn e hα)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) _) hS
  have hlog : log n ≤ log (bZero p δ) := log_le_log (by linarith) (by linarith)
  have he : conjExp p ^ p ≤ c / log n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlog 2)
      (rpow_nonneg hq.le p)) (le_max_right _ _)
  apply (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hS).trans
  refine sum_nonneg fun k hk => rpow_nonneg (mul_nonneg (by positivity) ?_) _
  refine sum_nonneg fun j hj => (apos hp hb hα (mem_Icc.mp hj).1 ?_).le
  exact add_le_add_left (Nat.cast_le.mpr ((mem_Icc.mp hj).2.trans (mem_Icc.mp hk).2)) _

