-- Prove2me | solution 1 for KhintchineTwoRegime.fourProfile_attains_bound
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T16:35:14.821+00:00
-- url     : https://prove2.me/submissions/c5167a89-0edf-4a9c-a61e-e70192206eff

import Mathlib
import Definitions.hex_30.hex_f6.Def_KhintchineTwoRegime_K
import Definitions.hex_ad.hex_b0.Def_KhintchineTwoRegime_Cn
import Definitions.hex_25.hex_85.Def_KhintchineTwoRegime_fourProfile

open KhintchineTwoRegime HighDimProb.SparseRecovery

theorem fourK_consSum (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ ε, f ε = ∑ b : Bool, ∑ ε : Fin m → Bool, f (Fin.cons b ε) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem fourK_peel (m k : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    ∑ ε : Fin (m + 1) → Bool,
        |a + ∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * c (k + i.val)| =
      ∑ ε : Fin m → Bool,
        |(a + c k) + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val)| +
      ∑ ε : Fin m → Bool,
        |(a - c k) + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val)| := by
  rw [fourK_consSum, Fintype.sum_bool]
  have h : ∀ (b : Bool) (ε : Fin m → Bool),
      ∑ i : Fin (m + 1), (if (Fin.cons b ε : Fin (m + 1) → Bool) i then (1 : ℝ) else -1) *
          c (k + i.val)
        = (if b then (1 : ℝ) else -1) * c k +
          ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val) := by
    intro b ε
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + (i.val + 1) = k + 1 + i.val by ring]
  simp only [h]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1; simp only [if_true, one_mul]; ring
  · refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1; simp only [Bool.false_eq_true, if_false, neg_mul, one_mul]; ring

theorem fourK_base (m k : ℕ) (c : ℕ → ℝ) (hc : ∀ i : ℕ, c (k + i) = 0) (a : ℝ) :
    ∑ ε : Fin m → Bool,
        |a + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + i.val)| = 2 ^ m * |a| := by
  simp [hc]

theorem fourK_sum_four (n : ℕ) (hn : 4 ≤ n) (g : ℕ → ℝ)
    (hg : ∀ k, 4 ≤ k → g k = 0) :
    ∑ i : Fin n, g i.val = g 0 + g 1 + g 2 + g 3 := by
  rw [Fin.sum_univ_eq_sum_range g n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add, Finset.sum_eq_zero (f := fun x => g (4 + x)) (fun x _ => hg _ (by omega))]
  simp [Finset.sum_range_succ]

theorem solution (n : ℕ) (hn : 4 ≤ n) (τ : ℝ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ Real.sqrt (2 - Real.sqrt 2)) :
    fourProfile n τ ∈ Cn n τ ∧
      K n (fourProfile n τ) =
        1 / Real.sqrt 2 + (Real.sqrt (1 - τ ^ 2 / 4) - τ) * (τ / (2 * Real.sqrt 2)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hs2lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2gt : 1414 / 1000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht : τ ^ 2 ≤ 2 - Real.sqrt 2 := by
    have := pow_le_pow_left₀ hτ₀ hτ₁ 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hd : Real.sqrt 2 ≤ 2 - τ ^ 2 := by linarith
  have hdsq : 2 ≤ (2 - τ ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ hs2p.le hd 2; linarith
  have hvrad : 0 ≤ 1 - τ ^ 2 / 4 := by nlinarith
  have hv2 : Real.sqrt (1 - τ ^ 2 / 4) ^ 2 = 1 - τ ^ 2 / 4 := Real.sq_sqrt hvrad
  have hv0 : 0 ≤ Real.sqrt (1 - τ ^ 2 / 4) := Real.sqrt_nonneg _
  generalize hV : Real.sqrt (1 - τ ^ 2 / 4) = v at hv2 hv0
  have hr0 : 0 ≤ (1 - τ ^ 2 / 2) / Real.sqrt 2 := by
    apply div_nonneg _ hs2p.le; nlinarith
  have hs0 : 0 ≤ τ / Real.sqrt 2 * v := by positivity
  have hr2 : ((1 - τ ^ 2 / 2) / Real.sqrt 2) ^ 2 = (1 - τ ^ 2 / 2) ^ 2 / 2 := by
    rw [div_pow, hs2]
  have hsq2 : (τ / Real.sqrt 2 * v) ^ 2 = τ ^ 2 * (1 - τ ^ 2 / 4) / 2 := by
    rw [mul_pow, div_pow, hs2, hv2]; ring
  have hrs : τ / Real.sqrt 2 * v ≤ (1 - τ ^ 2 / 2) / Real.sqrt 2 := by
    have h : (τ / Real.sqrt 2 * v) ^ 2 ≤ ((1 - τ ^ 2 / 2) / Real.sqrt 2) ^ 2 := by
      rw [hr2, hsq2]; nlinarith
    nlinarith
  have hinv : (1 - τ ^ 2 / 2) / Real.sqrt 2 - 1 / Real.sqrt 2 = -(τ ^ 2 / 2) / Real.sqrt 2 := by
    ring
  have hd2 : ((1 - τ ^ 2 / 2) / Real.sqrt 2 - (Real.sqrt 2)⁻¹) ^ 2 = τ ^ 4 / 8 := by
    rw [← one_div, hinv, div_pow, hs2]; ring
  have hRHS : 1 / Real.sqrt 2 + (v - τ) * (τ / (2 * Real.sqrt 2))
      = (1 - τ ^ 2 / 2) / Real.sqrt 2 + (τ / Real.sqrt 2 * v) / 2 := by
    field_simp; ring
  rw [hRHS]
  generalize hR : (1 - τ ^ 2 / 2) / Real.sqrt 2 = r at hr0 hrs hr2 hd2
  generalize hS : τ / Real.sqrt 2 * v = s at hs0 hrs hsq2
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    simp only [fourProfile, hV, hR, hS]
    split_ifs <;> first | omega | linarith | exact le_refl _
  · intro i
    simp only [fourProfile, hV, hR, hS]
    split_ifs <;> first | positivity | exact le_refl _ | linarith
  · unfold l2Norm
    have e := fourK_sum_four n hn
      (fun k => (if k < 2 then r else if k < 4 then s else 0) ^ 2)
      (by intro k hk; rw [if_neg (by omega), if_neg (by omega)]; ring)
    simp only [fourProfile, hV, hR, hS]
    rw [e]
    norm_num
    rw [hr2, hsq2]; ring
  · unfold l2Norm
    have e := fourK_sum_four n hn
      (fun k => ((if k < 2 then r else if k < 4 then s else 0)
        - (if k < 2 then 1 / Real.sqrt 2 else 0)) ^ 2)
      (by intro k hk; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring)
    simp only [Pi.sub_apply, fourProfile, omegaStar, hV, hR, hS]
    rw [e]
    norm_num
    rw [hd2, hsq2]
    rw [show τ ^ 4 / 8 + τ ^ 4 / 8 + τ ^ 2 * (1 - τ ^ 2 / 4) / 2 + τ ^ 2 * (1 - τ ^ 2 / 4) / 2
        = τ ^ 2 by ring]
    exact Real.sqrt_sq hτ₀
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
    set c : ℕ → ℝ := fun k => if k < 2 then r else if k < 4 then s else 0 with hc
    have hK : K (m + 1 + 1 + 1 + 1) (fourProfile (m + 1 + 1 + 1 + 1) τ) =
        ((2 : ℝ) ^ (m + 1 + 1 + 1 + 1))⁻¹ *
          ∑ ε : Fin (m + 1 + 1 + 1 + 1) → Bool,
            |0 + ∑ i, (if ε i then (1 : ℝ) else -1) * c (0 + i.val)| := by
      unfold K
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [fourProfile, hc, zero_add, hV, hR, hS]
    rw [hK]
    have hbase : ∀ a : ℝ, ∑ ε : Fin m → Bool,
        |a + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (0 + 1 + 1 + 1 + 1 + i.val)|
          = 2 ^ m * |a| :=
      fourK_base m (0 + 1 + 1 + 1 + 1) c
        (by intro i; simp only [hc]; rw [if_neg (by omega), if_neg (by omega)])
    simp only [fourK_peel, hbase]
    simp only [hc]
    norm_num
    rw [abs_of_nonneg (show (0:ℝ) ≤ r + r + s + s by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r - s - s by linarith), abs_of_nonneg (show (0:ℝ) ≤ s + s by linarith), abs_of_nonpos (show -s - s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r + s + s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r - s - s ≤ (0:ℝ) by linarith)]
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    field_simp
    ring
