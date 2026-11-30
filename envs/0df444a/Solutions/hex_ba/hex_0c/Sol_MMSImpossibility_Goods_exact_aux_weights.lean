-- Prove2me | solution 1 for MMSImpossibility.Goods.exact_aux_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:50.054655+00:00
-- url     : https://prove2.me/submissions/03d48a0f-dd24-4af1-994a-1c158b509810

import Mathlib
import Definitions.hex_43.hex_df.Def_MMSImpossibility_Goods_Setting
import Definitions.hex_45.hex_8a.Def_MMSImpossibility_Goods_Code
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base

open MMSImpossibility.Goods MMSImpossibility.Goods.Base

namespace EAX

theorem clog_bound (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    16 ≤ Nat.clog 2 n ∧ 2 * kOf n + 2 ≤ n := by
  have hclog : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  refine ⟨hclog, ?_⟩
  have h1 : 2 ^ (Nat.clog 2 n - 1) < n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n) (by omega)
    rwa [Nat.pred_eq_sub_one] at this
  have h2 : ∀ c, 16 ≤ c → 16 * c + 2 ≤ 2 ^ (c - 1) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c hc ih =>
      have : 2 ^ (c + 1 - 1) = 2 * 2 ^ (c - 1) := by
        rw [show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ]; ring
      omega
  have := h2 _ hclog
  unfold kOf; omega

/-- each auxiliary weight is `k` times an integer (for even `k`) -/
theorem weight_mul (k c : ℕ) (hk : k = 2 * c) (g : Good k) : ∃ z : ℤ, weight g = (k : ℝ) * z := by
  have hkc : (k : ℝ) = 2 * c := by rw [hk]; push_cast; ring
  cases g with
  | Z j => exact ⟨68 * k ^ 2 - 17 * k, by simp only [weight, Tw, Hw]; push_cast; ring⟩
  | X j => exact ⟨6 * k + j, by simp only [weight, xw]; push_cast; ring⟩
  | Y j => exact ⟨11 * k - j, by simp only [weight, xw, Hw]; push_cast; ring⟩
  | G h => exact ⟨17 * k, by simp only [weight, Hw]; push_cast; ring⟩
  | P => exact ⟨61 * k ^ 2 + c, by simp only [weight, Tw, Hw, Uw]; push_cast; rw [hkc]; ring⟩
  | Q => exact ⟨58 * k ^ 2 - c, by simp only [weight, Tw, Hw, Uw]; push_cast; rw [hkc]; ring⟩
  | D t => exact ⟨68 * k ^ 2, by simp only [weight, Tw, Hw]; push_cast; ring⟩

theorem weight_pos (k : ℕ) (hk : 1 ≤ k) (g : Good k) : 0 < weight g := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  cases g with
  | Z j => simp only [weight, Tw, Hw]; nlinarith
  | X j => simp only [weight, xw]; positivity
  | Y j =>
    simp only [weight, xw, Hw]
    have hj : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast j.isLt
    nlinarith
  | G h => simp only [weight, Hw]; positivity
  | P => simp only [weight, Tw, Hw, Uw]; nlinarith
  | Q => simp only [weight, Tw, Hw, Uw]; nlinarith
  | D t => simp only [weight, Tw, Hw]; positivity

theorem weightB_mul (n k c : ℕ) (hk : k = 2 * c) (B : Finset (Fin (n + 5 * k))) :
    ∃ z : ℤ, weightB B = (k : ℝ) * z := by
  choose f hf using weight_mul k c hk
  refine ⟨∑ g ∈ B, f (decode n k g), ?_⟩
  unfold weightB; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => hf _

theorem total_weight (n k : ℕ) (hn : 2 * k + 2 ≤ n) :
    weightB (Finset.univ : Finset (Fin (n + 5 * k))) = (n : ℝ) * Tw k := by
  unfold weightB
  rw [sum_univ_decode n k hn weight]
  simp only [weight]
  have hXY : ∑ j : Fin (2 * k), xw k j + ∑ j : Fin (2 * k), (Hw k - xw k j) =
      ∑ j : Fin (2 * k), Hw k := by
    rw [← Finset.sum_add_distrib]; congr 1; ext; ring
  have e : (∑ j : Fin (2 * k), (Tw k - Hw k)) + ∑ j : Fin (2 * k), xw k j +
      ∑ j : Fin (2 * k), (Hw k - xw k j) = (∑ j : Fin (2 * k), (Tw k - Hw k)) +
      ∑ j : Fin (2 * k), Hw k := by rw [add_assoc, hXY]
  rw [e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
    nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  simp only [Tw]; ring

noncomputable def lowW {k : ℕ} (g : Good k) : ℝ := if IsLow g then weight g else 0

theorem low_total (n k : ℕ) (hn : 2 * k + 2 ≤ n) :
    ∑ i : Fin (n + 5 * k), lowW (decode n k i) = 3 * k * Hw k := by
  rw [sum_univ_decode n k hn lowW]
  simp only [lowW, IsLow, IsHigh, not_true_eq_false, not_false_eq_true, if_true, if_false,
    Finset.sum_const_zero, add_zero, zero_add, weight]
  rw [← Finset.sum_add_distrib]
  simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

theorem low_weight_le (n k : ℕ) (hn : 2 * k + 2 ≤ n) (hk : 1 ≤ k)
    (B : Finset (Fin (n + 5 * k))) (hB : ∀ g ∈ B, IsLow (decode n k g)) :
    weightB B ≤ 3 * k * Hw k := by
  rw [← low_total n k hn]
  unfold weightB
  have : ∑ g ∈ B, weight (decode n k g) = ∑ g ∈ B, lowW (decode n k g) :=
    Finset.sum_congr rfl fun g hg => by simp [lowW, hB g hg]
  rw [this]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => ?_
  unfold lowW; split_ifs
  · exact (weight_pos k hk _).le
  · exact le_rfl

def labY {k : ℕ} (S : Finset (Fin (2 * k))) : Good k → ℝ
  | .Y j => if j ∈ S then 1 else 0
  | _ => 0

theorem labY_nonneg {k : ℕ} (S : Finset (Fin (2 * k))) (g : Good k) : 0 ≤ labY S g := by
  cases g <;> simp only [labY] <;> try split_ifs
  all_goals norm_num

theorem corr_le {k : ℕ} (S : Finset (Fin (2 * k))) (g : Good k) :
    corr S g ≤ (if IsHigh g then 1 else 0) + labY S g := by
  have : (0 : ℝ) ≤ k := by positivity
  cases g <;> simp only [corr, labY, IsHigh] <;> (try split_ifs) <;> (try norm_num)
  all_goals linarith

theorem labY_total (n k : ℕ) (hn : 2 * k + 2 ≤ n) (S : Finset (Fin (2 * k))) :
    ∑ i : Fin (n + 5 * k), labY S (decode n k i) = S.card := by
  rw [sum_univ_decode n k hn (labY S)]
  simp [labY]

theorem corrB_le (n k : ℕ) (hn : 2 * k + 2 ≤ n) (S : Finset (Fin (2 * k)))
    (B : Finset (Fin (n + 5 * k))) :
    corrB S B ≤ (highCount B : ℝ) + S.card := by
  unfold corrB
  refine (Finset.sum_le_sum fun g _ => corr_le S (decode n k g)).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · unfold highCount
    rw [Finset.sum_boole]
  · rw [← labY_total n k hn S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun g _ _ => labY_nonneg S _

theorem labelSet_card_le {k : ℕ} (a : Fin k → Fin 2) : (labelSet a).card ≤ k := by
  unfold labelSet
  exact (Finset.card_image_le).trans (by simp)

end EAX

open EAX in
theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i)) :
    (∀ i, highCount (bundle A i) = 1 ∧
      corrB (labelSet (σ i)) (bundle A i) ≤ (kOf n : ℝ) + 1 ∧
      weightB (bundle A i) = Tw (kOf n) ∧
      -ell (kOf n) ≤ corrB (labelSet (σ i)) (bundle A i)) ∧
    (∀ g : Fin (n + 5 * kOf n), (∃ t, decode n (kOf n) g = Good.D t) →
      bundle A (A g) = {g}) := by
  obtain ⟨hclog, h2k⟩ := clog_bound n hn
  have hk1 : 1 ≤ kOf n := by unfold kOf; omega
  have hkR : (1 : ℝ) ≤ kOf n := by exact_mod_cast hk1
  have hmu : mu (kOf n) = 3 * Tw (kOf n) := rfl
  have hT : Tw (kOf n) = 68 * (kOf n : ℝ) ^ 3 := by simp only [Tw, Hw]; ring
  have hH : Hw (kOf n) = 17 * (kOf n : ℝ) ^ 2 := rfl
  have hell : ell (kOf n) = (kOf n : ℝ) / 24 := rfl
  have hv : ∀ i, valuation n σ i (bundle A i) =
      3 * weightB (bundle A i) + corrB (labelSet (σ i)) (bundle A i) :=
    fun i => valuation_eq n σ i _
  have hcard : ∀ i, ((labelSet (σ i)).card : ℝ) ≤ kOf n := fun i => by
    exact_mod_cast labelSet_card_le (σ i)
  -- Step 1: every bundle contains a high good
  have hhigh1 : ∀ i, 1 ≤ highCount (bundle A i) := by
    intro i
    by_contra h0
    have h0 : highCount (bundle A i) = 0 := by omega
    have hlow : ∀ g ∈ bundle A i, IsLow (decode n (kOf n) g) := by
      intro g hg hhi
      have : g ∈ (bundle A i).filter (fun g => IsHigh (decode n (kOf n) g)) :=
        Finset.mem_filter.2 ⟨hg, hhi⟩
      unfold highCount at h0
      rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
    have hw := low_weight_le n (kOf n) h2k hk1 _ hlow
    have hc := corrB_le n (kOf n) h2k (labelSet (σ i)) (bundle A i)
    rw [h0] at hc
    have := hA i; rw [hv i, hmu, hell, hT] at this
    rw [hH] at hw
    have := hcard i
    push_cast at hc
    nlinarith
  -- Step 2: exactly one
  have hsumhigh : ∑ i, highCount (bundle A i) = n := by
    unfold highCount
    simp_rw [Finset.card_filter]
    rw [sum_bundles A (fun g => if IsHigh (decode n (kOf n) g) then 1 else 0)]
    rw [← Finset.card_filter]
    exact card_high n (kOf n) h2k
  have hhigh : ∀ i, highCount (bundle A i) = 1 := by
    intro i
    by_contra hne
    have hlt : ∑ _i : Fin n, 1 < ∑ i, highCount (bundle A i) :=
      Finset.sum_lt_sum (fun j _ => hhigh1 j) ⟨i, Finset.mem_univ _, by
        have := hhigh1 i; omega⟩
    simp at hlt; omega
  -- Step 3: correction ≤ k + 1
  have hcorr : ∀ i, corrB (labelSet (σ i)) (bundle A i) ≤ (kOf n : ℝ) + 1 := by
    intro i
    have hc := corrB_le n (kOf n) h2k (labelSet (σ i)) (bundle A i)
    rw [hhigh i] at hc; have := hcard i; push_cast at hc; linarith
  -- Step 4: weight ≥ T
  have hwge : ∀ i, Tw (kOf n) ≤ weightB (bundle A i) := by
    intro i
    by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := weightB_mul n (kOf n) (4 * Nat.clog 2 n) (by unfold kOf; ring)
      (bundle A i)
    have hTz : Tw (kOf n) = (kOf n : ℝ) * ((68 * (kOf n : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [hT]; push_cast; ring
    rw [hz, hTz] at hlt
    have hkpos : (0 : ℝ) < kOf n := by linarith
    have hz1 : (z : ℝ) < ((68 * (kOf n : ℤ) ^ 2 : ℤ) : ℝ) := lt_of_mul_lt_mul_left hlt hkpos.le
    have hz2 : z ≤ 68 * (kOf n : ℤ) ^ 2 - 1 := by
      have : z < 68 * (kOf n : ℤ) ^ 2 := by exact_mod_cast hz1
      omega
    have hz3 : (z : ℝ) ≤ 68 * (kOf n : ℝ) ^ 2 - 1 := by exact_mod_cast hz2
    have hw : weightB (bundle A i) ≤ Tw (kOf n) - kOf n := by
      rw [hz, hT]; nlinarith
    have := hA i; rw [hv i, hmu, hell] at this
    have := hcorr i
    nlinarith
  -- Step 5: weight = T
  have htot : ∑ i, weightB (bundle A i) = (n : ℝ) * Tw (kOf n) := by
    unfold weightB
    rw [sum_bundles A (fun g => weight (decode n (kOf n) g))]
    exact total_weight n (kOf n) h2k
  have hweq : ∀ i, weightB (bundle A i) = Tw (kOf n) := by
    have h0 : ∑ i, (weightB (bundle A i) - Tw (kOf n)) = 0 := by
      rw [Finset.sum_sub_distrib, htot]; simp
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hwge j))).1 h0 i
      (Finset.mem_univ _)
    linarith
  refine ⟨fun i => ⟨hhigh i, hcorr i, hweq i, ?_⟩, ?_⟩
  · have := hA i; rw [hv i, hmu, hweq i] at this; linarith
  · rintro g ⟨t, ht⟩
    ext g'
    rw [mem_bundle, Finset.mem_singleton]
    constructor
    · intro hg'
      by_contra hne
      have hsub : ({g, g'} : Finset _) ⊆ bundle A (A g) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact (mem_bundle _ _ _).2 rfl
        · exact (mem_bundle _ _ _).2 hg'
      have hle : weight (decode n (kOf n) g) + weight (decode n (kOf n) g') ≤
          weightB (bundle A (A g)) := by
        rw [← Finset.sum_pair (f := fun x => weight (decode n (kOf n) x)) (Ne.symm hne)]
        unfold weightB
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun x _ _ => (weight_pos _ hk1 _).le
      rw [hweq, ht] at hle
      have := weight_pos _ hk1 (decode n (kOf n) g')
      have hD : weight (Good.D t : Good (kOf n)) = Tw (kOf n) := rfl
      rw [hD] at hle
      linarith
    · rintro rfl; rfl
