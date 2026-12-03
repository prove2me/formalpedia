-- Prove2me | solution 1 for IIDMultiItem.TwoPoint.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:33:31.665245+00:00
-- url     : https://prove2.me/submissions/c5d7114c-7692-4e08-bd64-b576639f3c45

import Mathlib
import Definitions.hex_9b.hex_bf.Def_IIDMultiItem_TwoPoint_Counts

open IIDMultiItem.TwoPoint

/-- `C(c+r, r+1+j) / (c C(c+r, r))`, the coefficient of `x^(j+1)` in `Pr[R > r] / (c Pr[R = r])`. -/
noncomputable def iml31_h (c r j : ℕ) : ℝ :=
  ((c + r).choose (r + 1 + j) : ℝ) / ((c : ℝ) * ((c + r).choose r : ℝ))

lemma iml31_h_zero (c r : ℕ) (hc : 1 ≤ c) : iml31_h c r 0 = 1 / ((r : ℝ) + 1) := by
  unfold iml31_h
  have e := Nat.choose_succ_right_eq (c + r) r
  rw [show c + r - r = c by omega] at e
  have e' : ((c + r).choose (r + 1) : ℝ) * ((r : ℝ) + 1) = ((c + r).choose r : ℝ) * c := by
    exact_mod_cast e
  have h1 : (0 : ℝ) < (c + r).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [add_zero, div_eq_div_iff (by positivity) (by positivity)]
  linarith

lemma iml31_h_succ (c r j : ℕ) (hc : 1 ≤ c) :
    iml31_h c r (j + 1) = iml31_h c r j * (((c - 1 - j : ℕ) : ℝ) / ((r : ℝ) + 2 + j)) := by
  unfold iml31_h
  have e := Nat.choose_succ_right_eq (c + r) (r + 1 + j)
  rw [show c + r - (r + 1 + j) = c - 1 - j by omega] at e
  have e' : ((c + r).choose (r + 1 + (j + 1)) : ℝ) * ((r : ℝ) + 2 + j) =
      ((c + r).choose (r + 1 + j) : ℝ) * ((c - 1 - j : ℕ) : ℝ) := by
    rw [show r + 1 + (j + 1) = r + 1 + j + 1 by omega]
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast at this ⊢
    linarith
  have h3 : (0 : ℝ) < (r : ℝ) + 2 + j := by positivity
  have : (0 : ℝ) < (c + r).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_mul_div_comm, eq_div_iff (by positivity)]
  field_simp
  linarith

lemma iml31_h_nonneg (c r j : ℕ) : 0 ≤ iml31_h c r j := by
  unfold iml31_h; positivity

lemma iml31_h_mono (c c' r r' : ℕ) (hc' : 1 ≤ c') (hcc : c' ≤ c) (hr : r ≤ r') :
    ∀ j, j < c' → iml31_h c' r' j ≤ iml31_h c r j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [iml31_h_zero _ _ hc', iml31_h_zero _ _ (le_trans hc' hcc)]
    have : (r : ℝ) ≤ r' := by exact_mod_cast hr
    gcongr
  | succ j ih =>
    intro hj
    rw [iml31_h_succ _ _ _ hc', iml31_h_succ _ _ _ (le_trans hc' hcc)]
    have h1 := ih (by omega)
    have h2 : ((c' - 1 - j : ℕ) : ℝ) ≤ ((c - 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h3 : (r : ℝ) ≤ r' := by exact_mod_cast hr
    have h4 : ((c' - 1 - j : ℕ) : ℝ) / ((r' : ℝ) + 2 + j) ≤
        ((c - 1 - j : ℕ) : ℝ) / ((r : ℝ) + 2 + j) := by
      gcongr
    exact mul_le_mul h1 h4 (div_nonneg (Nat.cast_nonneg _) (by positivity)) (iml31_h_nonneg _ _ _)

lemma iml31_ratio (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c r : ℕ) (hc : 1 ≤ c) :
    binGt (c + r) (1 - p) r / ((c : ℝ) * binPmf (c + r) (1 - p) r) =
      ∑ j ∈ Finset.range c, iml31_h c r j * ((1 - p) / p) ^ (j + 1) := by
  have hq : 0 < 1 - p := by linarith
  have hch : (0 : ℝ) < (c + r).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hP : 0 < (c : ℝ) * binPmf (c + r) (1 - p) r := by
    unfold binPmf; rw [sub_sub_cancel]; positivity
  rw [div_eq_iff hP.ne']
  unfold binGt
  rw [show (Finset.range (c + r + 1)).filter (fun k => r < k) = Finset.Ico (r + 1) (c + r + 1) by
    ext k; simp; omega, Finset.sum_Ico_eq_sum_range, show c + r + 1 - (r + 1) = c by omega,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold binPmf iml31_h
  rw [sub_sub_cancel, show c + r - (r + 1 + j) = c - 1 - j by omega, show c + r - r = c by omega,
    show r + 1 + j = r + (j + 1) by omega, div_pow, pow_add (1 - p) r]
  have hpc : p ^ c = p ^ (c - 1 - j) * p ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpc]
  have : 0 < p ^ (j + 1) := by positivity
  field_simp

lemma iml31_G_lt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c c' r r' : ℕ) (hc' : 1 ≤ c')
    (hcc : c' ≤ c) (hr : r < r') :
    binGt (c' + r') (1 - p) r' / ((c' : ℝ) * binPmf (c' + r') (1 - p) r') <
      binGt (c + r) (1 - p) r / ((c : ℝ) * binPmf (c + r) (1 - p) r) := by
  rw [iml31_ratio p hp0 hp1 _ _ hc', iml31_ratio p hp0 hp1 _ _ (le_trans hc' hcc)]
  have hx : 0 < (1 - p) / p := div_pos (by linarith) hp0
  calc ∑ j ∈ Finset.range c', iml31_h c' r' j * ((1 - p) / p) ^ (j + 1)
      < ∑ j ∈ Finset.range c', iml31_h c r j * ((1 - p) / p) ^ (j + 1) := by
        apply Finset.sum_lt_sum
        · intro j hj
          rw [Finset.mem_range] at hj
          gcongr
          exact iml31_h_mono c c' r r' hc' hcc hr.le j hj
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [iml31_h_zero _ _ hc', iml31_h_zero _ _ (le_trans hc' hcc)]
          have : (r : ℝ) < r' := by exact_mod_cast hr
          gcongr
    _ ≤ ∑ j ∈ Finset.range c, iml31_h c r j * ((1 - p) / p) ^ (j + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcc)
        intro j _ _
        exact mul_nonneg (iml31_h_nonneg _ _ _) (by positivity)

lemma iml31_phi_lt (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c c' r r' : ℕ)
    (hc' : 1 ≤ c') (hcc : c' ≤ c) (hr : r < r') : phi a b p c r < phi a b p c' r' := by
  unfold phi
  rw [if_neg (by omega), if_neg (by omega), mul_div_assoc, mul_div_assoc]
  have := iml31_G_lt p hp0 hp1 c c' r r' hc' hcc hr
  have hd : 0 < b - a := by linarith
  nlinarith

theorem solution (a b p : ℝ) (_ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ c : ℕ, 1 ≤ c → StrictMono (fun r : ℕ => phi a b p c r)) ∧
    (∀ d : ℕ, 2 ≤ d → StrictMonoOn (fun k : ℕ => phi a b p (d - k) k) (Set.Iio d)) := by
  refine ⟨fun c hc r r' hr => iml31_phi_lt a b p hab hp0 hp1 c c r r' hc le_rfl hr, ?_⟩
  intro d _ k hk k' hk' hkk
  simp only [Set.mem_Iio] at hk hk'
  exact iml31_phi_lt a b p hab hp0 hp1 (d - k) (d - k') k k' (by omega) (by omega) hkk
