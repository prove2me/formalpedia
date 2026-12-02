-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:01:32.604859+00:00
-- url     : https://prove2.me/submissions/67dcdb1b-5805-4cb5-837d-45af3dd0d977

import Mathlib
import Definitions.hex_40.hex_40.Def_MoneyBurningTrade_IndependentSurplus_NormalizedMechanism
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB

open MeasureTheory

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace Sol_MBT
open MoneyBurningTrade.IndependentSurplus Set

def Hyp (G : Grid) (τ : ℝ) : Prop := IsGrid G ∧ 0 < τ ∧ τ < minGap G / 2

variable {G : Grid} {τ : ℝ}

/-! ### Grid and thresholds -/

lemma q_lt (H : Hyp G τ) {i j : ℕ} (hij : i < j) (hj : j ≤ G.n) : G.q i < G.q j :=
  H.1.2.2.2 i j hij hj

lemma q_le (H : Hyp G τ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.n) : G.q i ≤ G.q j := by
  rcases hij.lt_or_eq with h | h
  · exact (q_lt H h hj).le
  · rw [h]

lemma gap (H : Hyp G τ) {k : ℕ} (hk : k < G.n) : 2 * τ < G.q (k+1) - G.q k := by
  have hmin : minGap G ≤ G.q (k+1) - G.q k := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro d ⟨i, hi1, hin, rfl⟩
      have := q_lt H (show i - 1 < i by omega) hin
      linarith
    · exact ⟨k+1, by omega, hk, by simp⟩
  linarith [H.2.2]

lemma sT_bounds (H : Hyp G τ) {k : ℕ} (hk : k ≤ G.n) :
    G.q k ≤ sellerThreshold G τ k ∧ sellerThreshold G τ k ≤ G.q k + τ := by
  have h0 := H.1.2.1; have hn := H.1.2.2.1; have := H.2.1
  unfold sellerThreshold
  split_ifs with h1 h2
  · rw [h1, h0]; constructor <;> linarith
  · rw [h2, hn]; constructor <;> linarith
  · constructor <;> linarith

lemma bT_bounds (H : Hyp G τ) {k : ℕ} (hk : k ≤ G.n) :
    G.q k - τ ≤ buyerThreshold G τ k ∧ buyerThreshold G τ k ≤ G.q k := by
  have h0 := H.1.2.1; have hn := H.1.2.2.1; have := H.2.1
  unfold buyerThreshold
  split_ifs with h1 h2
  · rw [h1, h0]; constructor <;> linarith
  · rw [h2, hn]; constructor <;> linarith
  · constructor <;> linarith

lemma sT_lt (H : Hyp G τ) {i j : ℕ} (hij : i < j) (hj : j ≤ G.n) :
    sellerThreshold G τ i < sellerThreshold G τ j := by
  have h1 := (sT_bounds H (show i ≤ G.n by omega)).2
  have h2 := (sT_bounds H hj).1
  have h3 := gap H (show i < G.n by omega)
  have h4 := q_le H (show i + 1 ≤ j by omega) hj
  linarith [H.2.1]

lemma sT_le (H : Hyp G τ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.n) :
    sellerThreshold G τ i ≤ sellerThreshold G τ j := by
  rcases hij.lt_or_eq with h | h
  · exact (sT_lt H h hj).le
  · rw [h]

lemma bT_lt (H : Hyp G τ) {i j : ℕ} (hij : i < j) (hj : j ≤ G.n) :
    buyerThreshold G τ i < buyerThreshold G τ j := by
  have h1 := (bT_bounds H (show i ≤ G.n by omega)).2
  have h2 := (bT_bounds H hj).1
  have h3 := gap H (show j - 1 < G.n by omega)
  have h4 := q_le H (show i ≤ j - 1 by omega) (show j - 1 ≤ G.n by omega)
  rw [show j - 1 + 1 = j by omega] at h3
  linarith [H.2.1]

lemma bT_le (H : Hyp G τ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.n) :
    buyerThreshold G τ i ≤ buyerThreshold G τ j := by
  rcases hij.lt_or_eq with h | h
  · exact (bT_lt H h hj).le
  · rw [h]

lemma key (H : Hyp G τ) {k : ℕ} (hk : k < G.n) :
    sellerThreshold G τ k < buyerThreshold G τ (k+1) := by
  have h1 := (sT_bounds H hk.le).2
  have h2 := (bT_bounds H (show k + 1 ≤ G.n by omega)).1
  have h3 := gap H hk
  linarith

lemma sT_n (H : Hyp G τ) : sellerThreshold G τ G.n = 1 := by
  have : G.n ≠ 0 := by have := H.1.1; omega
  simp [sellerThreshold, this]

lemma bT_0 : buyerThreshold G τ 0 = 0 := by simp [buyerThreshold]

/-! ### Indices -/

local notation "S" => sellerIndex G τ
local notation "B" => buyerIndex G τ
local notation "sT" => sellerThreshold G τ
local notation "bT" => buyerThreshold G τ

lemma S_mem (H : Hyp G τ) {s : ℝ} (hs : s ≤ 1) : S s ≤ G.n ∧ s ≤ sT (S s) := by
  have hne : ({r : ℕ | r ≤ G.n ∧ s ≤ sellerThreshold G τ r}).Nonempty :=
    ⟨G.n, le_rfl, by rw [sT_n H]; exact hs⟩
  exact Nat.sInf_mem hne

lemma S_le {s : ℝ} {k : ℕ} (hk : k ≤ G.n) (h : s ≤ sT k) : S s ≤ k := Nat.sInf_le ⟨hk, h⟩

lemma S_mono (H : Hyp G τ) {s s' : ℝ} (h : s ≤ s') (h' : s' ≤ 1) : S s ≤ S s' :=
  S_le (S_mem H h').1 (h.trans (S_mem H h').2)

lemma S_ge (H : Hyp G τ) {z : ℝ} (hz : z ≤ 1) {k : ℕ} (hk : k < G.n) (h : sT k < z) :
    k + 1 ≤ S z := by
  by_contra hc
  push_neg at hc
  have h1 := S_mem H hz
  have h2 := sT_le H (show S z ≤ k by omega) hk.le
  linarith [h1.2]

lemma B_bdd (b : ℝ) : BddAbove {r : ℕ | r ≤ G.n ∧ buyerThreshold G τ r ≤ b} := by
  refine ⟨G.n, ?_⟩
  intro r hr
  exact hr.1

lemma B_mem {b : ℝ} (hb : 0 ≤ b) : B b ≤ G.n ∧ bT (B b) ≤ b := by
  have hne : ({r : ℕ | r ≤ G.n ∧ buyerThreshold G τ r ≤ b}).Nonempty :=
    ⟨0, Nat.zero_le _, by rw [bT_0]; exact hb⟩
  exact Nat.sSup_mem hne (B_bdd b)

lemma B_ge {b : ℝ} {k : ℕ} (hk : k ≤ G.n) (h : bT k ≤ b) : k ≤ B b :=
  le_csSup (B_bdd b) ⟨hk, h⟩

lemma B_mono {b b' : ℝ} (hb : 0 ≤ b) (h : b ≤ b') : B b ≤ B b' :=
  B_ge (B_mem hb).1 ((B_mem hb).2.trans h)

lemma B_lt (H : Hyp G τ) {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : k ≤ G.n) (h : z < bT k) : B z < k := by
  by_contra hc
  push_neg at hc
  have h1 := B_mem (G := G) (τ := τ) hz
  have h2 := bT_le H hc h1.1
  linarith [h1.2]

lemma B_le_S (H : Hyp G τ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : B z ≤ S z := by
  by_contra hc
  push_neg at hc
  have h1 := B_mem (G := G) (τ := τ) hz0
  have h2 := S_mem H hz1
  have h3 := bT_le H (show S z + 1 ≤ B z by omega) h1.1
  have h4 := key H (show S z < G.n by omega)
  linarith [h1.2, h2.2]

/-! ### Growth factor -/

def Vset (G : Grid) (τ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ G.n ∧
    v = (G.q (j - 1) - G.q i + 2 * τ) /
      (G.q j - G.q (i - 1) - (if 1 < i then τ else 0) -
        (if j < G.n then τ else 0))}

lemma g_eq : growthFactor G τ = 1 + sSup (Vset G τ) := rfl

lemma V_bdd : BddAbove (Vset G τ) := by
  apply Set.Finite.bddAbove
  apply (Set.finite_range (fun p : Fin (G.n+1) × Fin (G.n+1) =>
    (G.q (p.2.val - 1) - G.q p.1.val + 2 * τ) /
      (G.q p.2.val - G.q (p.1.val - 1) - (if 1 < p.1.val then τ else 0) -
        (if p.2.val < G.n then τ else 0)))).subset
  rintro v ⟨i, j, hi, hij, hj, rfl⟩
  exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩

lemma den_eq (H : Hyp G τ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ G.n) :
    G.q j - G.q (i - 1) - (if 1 < i then τ else 0) - (if j < G.n then τ else 0) =
      bT j - sT (i - 1) := by
  have h0 := H.1.2.1; have hn := H.1.2.2.1
  have hb : bT j = G.q j - (if j < G.n then τ else 0) := by
    unfold buyerThreshold
    rw [if_neg (by omega)]
    by_cases hjn : j = G.n
    · rw [if_pos hjn, if_neg (by omega), hjn, hn]; ring
    · rw [if_neg hjn, if_pos (by omega)]
  have hs : sT (i - 1) = G.q (i - 1) + (if 1 < i then τ else 0) := by
    unfold sellerThreshold
    rw [if_neg (show i - 1 ≠ G.n by omega)]
    by_cases hi1 : i - 1 = 0
    · rw [if_pos hi1, if_neg (by omega), hi1, h0]; ring
    · rw [if_neg hi1, if_pos (by omega)]
  rw [hb, hs]; ring

lemma num_eq {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ G.n) :
    G.q (j - 1) - G.q i + 2 * τ = sT (j - 1) - bT i := by
  unfold sellerThreshold buyerThreshold
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

lemma den_pos (H : Hyp G τ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ G.n) :
    0 < bT j - sT (i - 1) := by
  have h1 := key H (show i - 1 < G.n by omega)
  rw [show i - 1 + 1 = i by omega] at h1
  have h2 := bT_le H hij.le hj
  linarith

lemma grid_ineq (H : Hyp G τ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ G.n) :
    sT (j - 1) - bT i ≤ (growthFactor G τ - 1) * (bT j - sT (i - 1)) := by
  have hd := den_pos H hi hij hj
  have hv : (sT (j - 1) - bT i) / (bT j - sT (i - 1)) ∈ Vset G τ :=
    ⟨i, j, hi, hij, hj, by rw [den_eq H hi hij hj, num_eq hi hij hj]⟩
  have := le_csSup V_bdd hv
  rw [g_eq]
  rw [div_le_iff₀ hd] at this
  linarith

lemma g_gt_one (H : Hyp G τ) : 1 < growthFactor G τ := by
  have hn := H.1.1
  have hd := den_pos H (i := 1) (j := 2) le_rfl (by norm_num) hn
  have hnum : 0 < sT (2 - 1) - bT 1 := by
    rw [← num_eq (G := G) (τ := τ) le_rfl (by norm_num) hn]; simp; linarith [H.2.1]
  have hv : (sT (2 - 1) - bT 1) / (bT 2 - sT (1 - 1)) ∈ Vset G τ :=
    ⟨1, 2, le_rfl, by norm_num, hn, by rw [den_eq H le_rfl (by norm_num) hn,
      num_eq le_rfl (by norm_num) hn]⟩
  have := le_csSup V_bdd hv
  have hp : 0 < (sT (2 - 1) - bT 1) / (bT 2 - sT (1 - 1)) := div_pos hnum hd
  rw [g_eq]; linarith

/-! ### The allocation table -/

noncomputable def hh (G : Grid) (τ : ℝ) (k m : ℕ) : ℝ :=
  if k < m then growthFactor G τ ^ ((m : ℤ) - (k : ℤ) - 1) / growthFactor G τ ^ (G.n - 1)
  else 0

local notation "gF" => growthFactor G τ

lemma x_eq (s b : ℝ) : (normalizedMechanism G τ).x (s, b) = hh G τ (S s) (B b) := rfl

lemma pB_eq (r b : ℝ) : (normalizedMechanism G τ).pB (r, b) =
    if hh G τ (S r) (B b) = 0 then 0 else
      b * hh G τ (S r) (B b) - ∫ z in r..b, hh G τ (S r) (B z) := rfl

lemma pS_eq (s t : ℝ) : (normalizedMechanism G τ).pS (s, t) =
    if hh G τ (S s) (B t) = 0 then 0 else
      s * hh G τ (S s) (B t) + ∫ z in s..t, hh G τ (S z) (B t) := rfl

lemma gpow_pos (H : Hyp G τ) : 0 < gF ^ (G.n - 1) := pow_pos (by linarith [g_gt_one H]) _

lemma hh_nonneg (H : Hyp G τ) (k m : ℕ) : 0 ≤ hh G τ k m := by
  have := g_gt_one H
  unfold hh; split_ifs
  · exact div_nonneg (zpow_pos (by linarith) _).le (gpow_pos H).le
  · exact le_rfl

lemma hh_pos (H : Hyp G τ) {k m : ℕ} (h : k < m) : 0 < hh G τ k m := by
  have := g_gt_one H
  unfold hh; rw [if_pos h]
  exact div_pos (zpow_pos (by linarith) _) (gpow_pos H)

lemma hh_zero {k m : ℕ} (h : m ≤ k) : hh G τ k m = 0 := by
  unfold hh; rw [if_neg (by omega)]

lemma hh_le_one (H : Hyp G τ) {k m : ℕ} (hm : m ≤ G.n) : hh G τ k m ≤ 1 := by
  have hg := g_gt_one H
  unfold hh; split_ifs with h
  · rw [div_le_one (gpow_pos H), ← zpow_natCast]
    exact zpow_le_zpow_right₀ hg.le (by omega)
  · norm_num

lemma hh_mono_right (H : Hyp G τ) (k : ℕ) {m m' : ℕ} (h : m ≤ m') : hh G τ k m ≤ hh G τ k m' := by
  have hg := g_gt_one H
  by_cases hk : k < m
  · unfold hh; rw [if_pos hk, if_pos (by omega)]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ hg.le (by omega)) (gpow_pos H).le
  · rw [hh_zero (by omega)]; exact hh_nonneg H _ _

lemma hh_anti_left (H : Hyp G τ) (m : ℕ) {k k' : ℕ} (h : k' ≤ k) : hh G τ k m ≤ hh G τ k' m := by
  have hg := g_gt_one H
  by_cases hk : k < m
  · unfold hh; rw [if_pos hk, if_pos (by omega)]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ hg.le (by omega)) (gpow_pos H).le
  · rw [hh_zero (by omega)]; exact hh_nonneg H _ _

lemma hh_div_g (H : Hyp G τ) {k m : ℕ} (h : k < m) :
    hh G τ k m / gF = gF ^ ((m : ℤ) - (k : ℤ) - 1 - 1) / gF ^ (G.n - 1) := by
  have hg := g_gt_one H
  unfold hh
  rw [if_pos h, zpow_sub_one₀ (by linarith : gF ≠ 0) ((m : ℤ) - (k : ℤ) - 1)]
  generalize gF ^ ((m : ℤ) - (k : ℤ) - 1) = A
  ring

lemma hh_step_right (H : Hyp G τ) (k : ℕ) {m m' : ℕ} (h : m' + 1 ≤ m) :
    hh G τ k m' ≤ hh G τ k m / gF := by
  have hg := g_gt_one H
  by_cases hk : k < m'
  · rw [hh_div_g H (by omega)]
    unfold hh; rw [if_pos hk]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ hg.le (by omega)) (gpow_pos H).le
  · rw [hh_zero (by omega)]
    exact div_nonneg (hh_nonneg H _ _) (by linarith)

lemma hh_step_left (H : Hyp G τ) (m : ℕ) {k k' : ℕ} (h : k + 1 ≤ k') :
    hh G τ k' m ≤ hh G τ k m / gF := by
  have hg := g_gt_one H
  by_cases hk : k' < m
  · rw [hh_div_g H (by omega)]
    unfold hh; rw [if_pos hk]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ hg.le (by omega)) (gpow_pos H).le
  · rw [hh_zero (by omega)]
    exact div_nonneg (hh_nonneg H _ _) (by linarith)

/-! ### Integral helpers -/

lemma int_le_const {f : ℝ → ℝ} {a c K : ℝ} (hac : a ≤ c) (hf : IntervalIntegrable f volume a c)
    (h : ∀ z ∈ Ioo a c, f z ≤ K) : ∫ z in a..c, f z ≤ K * (c - a) := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hac hf intervalIntegrable_const h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

lemma const_le_int {f : ℝ → ℝ} {a c K : ℝ} (hac : a ≤ c) (hf : IntervalIntegrable f volume a c)
    (h : ∀ z ∈ Ioo a c, K ≤ f z) : K * (c - a) ≤ ∫ z in a..c, f z := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hac intervalIntegrable_const hf h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

lemma uIcc_sub {a c : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    uIcc a c ⊆ Icc 0 1 := by
  intro z hz
  rcases Set.mem_uIcc.1 hz with h | h
  · exact ⟨ha.1.trans h.1, h.2.trans hc.2⟩
  · exact ⟨hc.1.trans h.1, h.2.trans ha.2⟩

lemma mono_int_le {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Icc 0 1)) {b t : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : ∫ z in b..t, φ z ≤ (t - b) * φ t := by
  have hi : ∀ a c : ℝ, a ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 → IntervalIntegrable φ volume a c :=
    fun a c ha hc => (hφ.mono (uIcc_sub ha hc)).intervalIntegrable
  rcases le_total b t with h | h
  · have := int_le_const h (hi b t hb ht) (K := φ t) (fun z hz =>
      hφ ⟨hb.1.trans hz.1.le, hz.2.le.trans ht.2⟩ ht hz.2.le)
    linarith
  · have := const_le_int h (hi t b ht hb) (K := φ t) (fun z hz =>
      hφ ht ⟨ht.1.trans hz.1.le, hz.2.le.trans hb.2⟩ hz.1.le)
    rw [intervalIntegral.integral_symm]
    linarith

lemma anti_int_le {ψ : ℝ → ℝ} (hψ : AntitoneOn ψ (Icc 0 1)) {r s : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) : ∫ z in r..s, ψ z ≤ (s - r) * ψ r := by
  have hi : ∀ a c : ℝ, a ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 → IntervalIntegrable ψ volume a c :=
    fun a c ha hc => (hψ.mono (uIcc_sub ha hc)).intervalIntegrable
  rcases le_total r s with h | h
  · have := int_le_const h (hi r s hr hs) (K := ψ r) (fun z hz =>
      hψ hr ⟨hr.1.trans hz.1.le, hz.2.le.trans hs.2⟩ hz.1.le)
    linarith
  · have := const_le_int h (hi s r hs hr) (K := ψ r) (fun z hz =>
      hψ ⟨hs.1.trans hz.1.le, hz.2.le.trans hr.2⟩ hr hz.2.le)
    rw [intervalIntegral.integral_symm]
    linarith

lemma monoB (H : Hyp G τ) (k : ℕ) : MonotoneOn (fun z => hh G τ k (B z)) (Icc 0 1) :=
  fun _ hz _ _ hzw => hh_mono_right H k (B_mono hz.1 hzw)

lemma antiS (H : Hyp G τ) (m : ℕ) : AntitoneOn (fun z => hh G τ (S z) m) (Icc 0 1) :=
  fun _ _ _ hw hzw => hh_anti_left H m (S_mono H hzw hw.2)

lemma iiB (H : Hyp G τ) (k : ℕ) {a c : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun z => hh G τ k (B z)) volume a c :=
  ((monoB H k).mono (uIcc_sub ha hc)).intervalIntegrable

lemma iiS (H : Hyp G τ) (m : ℕ) {a c : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun z => hh G τ (S z) m) volume a c :=
  ((antiS H m).mono (uIcc_sub ha hc)).intervalIntegrable

/-! ### Utilities -/

lemma buyer_int_zero (H : Hyp G τ) {r b : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (h : hh G τ (S r) (B b) = 0 ∨ b ≤ r) : ∫ z in r..b, hh G τ (S r) (B z) = 0 := by
  have hrr : hh G τ (S r) (B r) = 0 := hh_zero (B_le_S H hr.1 hr.2)
  have hmax : hh G τ (S r) (B (max r b)) = 0 := by
    rcases h with h | h
    · rcases max_choice r b with e | e <;> rw [e] <;> assumption
    · rw [max_eq_left h]; exact hrr
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  intro z hz
  have hz' := uIcc_sub hr hb hz
  have hzm : z ≤ max r b := by
    rcases Set.mem_uIcc.1 hz with h | h
    · exact h.2.trans (le_max_right _ _)
    · exact h.2.trans (le_max_left _ _)
  apply le_antisymm _ (hh_nonneg H _ _)
  rw [← hmax]
  exact hh_mono_right H _ (B_mono hz'.1 hzm)

lemma buyer_util (H : Hyp G τ) {r b : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    b * (normalizedMechanism G τ).x (r, b) - (normalizedMechanism G τ).pB (r, b) =
      ∫ z in r..b, hh G τ (S r) (B z) := by
  rw [pB_eq, x_eq]
  split_ifs with h0
  · rw [buyer_int_zero H hr hb (Or.inl h0), h0]; ring
  · ring

lemma buyer_int_nonneg (H : Hyp G τ) {r b : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    0 ≤ ∫ z in r..b, hh G τ (S r) (B z) := by
  rcases le_total r b with h | h
  · exact intervalIntegral.integral_nonneg h (fun _ _ => hh_nonneg H _ _)
  · rw [buyer_int_zero H hr hb (Or.inr h)]

lemma seller_int_zero (H : Hyp G τ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : hh G τ (S s) (B t) = 0 ∨ t ≤ s) : ∫ z in s..t, hh G τ (S z) (B t) = 0 := by
  have htt : hh G τ (S t) (B t) = 0 := hh_zero (B_le_S H ht.1 ht.2)
  have hmin : hh G τ (S (min s t)) (B t) = 0 := by
    rcases h with h | h
    · rcases min_choice s t with e | e <;> rw [e] <;> assumption
    · rw [min_eq_right h]; exact htt
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  intro z hz
  have hz' := uIcc_sub hs ht hz
  have hzm : min s t ≤ z := by
    rcases Set.mem_uIcc.1 hz with h | h
    · exact (min_le_left _ _).trans h.1
    · exact (min_le_right _ _).trans h.1
  apply le_antisymm _ (hh_nonneg H _ _)
  rw [← hmin]
  exact hh_anti_left H _ (S_mono H hzm hz'.2)

lemma seller_util (H : Hyp G τ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (normalizedMechanism G τ).pS (s, t) - s * (normalizedMechanism G τ).x (s, t) =
      ∫ z in s..t, hh G τ (S z) (B t) := by
  rw [pS_eq, x_eq]
  split_ifs with h0
  · rw [seller_int_zero H hs ht (Or.inl h0), h0]; ring
  · ring

lemma seller_int_nonneg (H : Hyp G τ) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ ∫ z in s..t, hh G τ (S z) (B t) := by
  rcases le_total s t with h | h
  · exact intervalIntegral.integral_nonneg h (fun _ _ => hh_nonneg H _ _)
  · rw [seller_int_zero H hs ht (Or.inr h)]

/-! ### Weak budget balance: the core estimate -/

lemma wbb_core (H : Hyp G τ) {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hkm : S s < B b) :
    (∫ z in s..b, hh G τ (S s) (B z)) + (∫ z in s..b, hh G τ (S z) (B b)) ≤
      (b - s) * hh G τ (S s) (B b) := by
  have hBb := B_mem (G := G) (τ := τ) hb.1
  have hSs := S_mem H hs.2
  have hg := g_gt_one H
  have hX := hh_pos H hkm
  have hA1 : sT (S s) < bT (S s + 1) := key H (by omega)
  have hA12 : bT (S s + 1) ≤ bT (B b) := bT_le H (by omega) hBb.1
  have hC12 : sT (S s) ≤ sT (B b - 1) := sT_le H (by omega) (by omega)
  have hC2A2 : sT (B b - 1) < bT (B b) := by
    have := key H (show B b - 1 < G.n by omega)
    rwa [show B b - 1 + 1 = B b by omega] at this
  have mem : ∀ x : ℝ, s ≤ x → x ≤ b → x ∈ Icc (0:ℝ) 1 :=
    fun x h1 h2 => ⟨hs.1.trans h1, h2.trans hb.2⟩
  have hsb : s ≤ b := by linarith [hSs.2, hBb.2]
  have mA1 := mem (bT (S s + 1)) (by linarith [hSs.2]) (by linarith [hBb.2])
  have mA2 := mem (bT (B b)) (by linarith [hSs.2]) hBb.2
  have mC1 := mem (sT (S s)) hSs.2 (by linarith [hBb.2])
  have mC2 := mem (sT (B b - 1)) (by linarith [hSs.2]) (by linarith [hBb.2])
  have ms := mem s le_rfl hsb
  have mb := mem b hsb le_rfl
  set k := S s with hk
  set m := B b with hm
  set X := hh G τ k m with hXdef
  set A1 := bT (k + 1)
  set A2 := bT m
  set C1 := sT k
  set C2 := sT (m - 1)
  -- buyer-side integral
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iiB H k ms mA1) (iiB H k mA1 mb)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iiB H k mA1 mA2) (iiB H k mA2 mb)
  have I1 : ∫ z in s..A1, hh G τ k (B z) ≤ 0 * (A1 - s) :=
    int_le_const (by linarith [hSs.2]) (iiB H k ms mA1) (fun z hz => by
      have := B_lt H (hs.1.trans hz.1.le) (show k + 1 ≤ G.n by omega) hz.2
      rw [hh_zero (by omega)])
  have I2 : ∫ z in A1..A2, hh G τ k (B z) ≤ X / gF * (A2 - A1) :=
    int_le_const hA12 (iiB H k mA1 mA2) (fun z hz => by
      have := B_lt H (mA1.1.trans hz.1.le) hBb.1 hz.2
      exact hh_step_right H k (by omega))
  have I3 : ∫ z in A2..b, hh G τ k (B z) ≤ X * (b - A2) :=
    int_le_const hBb.2 (iiB H k mA2 mb) (fun z hz =>
      hh_mono_right H k (B_mono (mA2.1.trans hz.1.le) hz.2.le))
  -- seller-side integral
  have f1 := intervalIntegral.integral_add_adjacent_intervals (iiS H m ms mC1) (iiS H m mC1 mb)
  have f2 := intervalIntegral.integral_add_adjacent_intervals (iiS H m mC1 mC2) (iiS H m mC2 mb)
  have J1 : ∫ z in s..C1, hh G τ (S z) m ≤ X * (C1 - s) :=
    int_le_const hSs.2 (iiS H m ms mC1) (fun z hz =>
      hh_anti_left H m (S_mono H hz.1.le (hz.2.le.trans mC1.2)))
  have J2 : ∫ z in C1..C2, hh G τ (S z) m ≤ X / gF * (C2 - C1) :=
    int_le_const hC12 (iiS H m mC1 mC2) (fun z hz => by
      have := S_ge H (hz.2.le.trans mC2.2) (show k < G.n by omega) hz.1
      exact hh_step_left H m this)
  have J3 : ∫ z in C2..b, hh G τ (S z) m ≤ 0 * (b - C2) :=
    int_le_const (by linarith [hBb.2]) (iiS H m mC2 mb) (fun z hz => by
      have := S_ge H (hz.2.le.trans hb.2) (show m - 1 < G.n by omega) hz.1
      rw [hh_zero (by omega)])
  -- grid condition
  have hgrid : C2 - A1 ≤ (gF - 1) * (A2 - C1) := by
    by_cases hkm2 : k + 1 < m
    · have := grid_ineq H (i := k + 1) (j := m) (by omega) hkm2 hBb.1
      simpa using this
    · have hmk : m - 1 = k := by omega
      have : C2 = C1 := by simp only [C2, C1, hmk]
      have h0 : 0 ≤ (gF - 1) * (A2 - C1) := mul_nonneg (by linarith) (by linarith)
      linarith
  have hY0 : 0 ≤ X / gF := div_nonneg hX.le (by linarith)
  have hXY : X = X / gF * gF := by field_simp
  set Y := X / gF with hY
  have hh1 := mul_le_mul_of_nonneg_left hgrid hY0
  have tot : (∫ z in s..b, hh G τ k (B z)) + (∫ z in s..b, hh G τ (S z) m) ≤
      Y * (A2 - A1) + X * (b - A2) + X * (C1 - s) + Y * (C2 - C1) := by
    linarith
  refine tot.trans ?_
  rw [hXY]
  nlinarith [hh1]

/-! ### Mechanism properties -/


lemma x_nonneg (H : Hyp G τ) (s b : ℝ) : 0 ≤ (normalizedMechanism G τ).x (s, b) := by rw [x_eq]; exact hh_nonneg H _ _

lemma x_le_one (H : Hyp G τ) {s b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : (normalizedMechanism G τ).x (s, b) ≤ 1 := by
  rw [x_eq]; exact hh_le_one H (B_mem hb.1).1

lemma wbb (H : Hyp G τ) {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (normalizedMechanism G τ).pS (s, b) ≤ (normalizedMechanism G τ).pB (s, b) := by
  by_cases h0 : hh G τ (S s) (B b) = 0
  · rw [pS_eq, pB_eq, if_pos h0, if_pos h0]
  · have hkm : S s < B b := by
      by_contra hc; exact h0 (hh_zero (by omega))
    have u1 := buyer_util H hs hb
    have u2 := seller_util H hs hb
    have core := wbb_core H hs hb hkm
    rw [x_eq] at u1 u2
    have : (b - s) * hh G τ (S s) (B b) = b * hh G τ (S s) (B b) - s * hh G τ (S s) (B b) := by
      ring
    linarith

lemma dsic_buyer (H : Hyp G τ) {b t r : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    b * (normalizedMechanism G τ).x (r, t) - (normalizedMechanism G τ).pB (r, t) ≤ b * (normalizedMechanism G τ).x (r, b) - (normalizedMechanism G τ).pB (r, b) := by
  rw [buyer_util H hr hb]
  by_cases h0 : hh G τ (S r) (B t) = 0
  · rw [pB_eq, x_eq, if_pos h0, h0]
    simpa using buyer_int_nonneg H hr hb
  · have u := buyer_util H hr ht
    have e := intervalIntegral.integral_interval_sub_left (iiB H (S r) hr ht) (iiB H (S r) hr hb)
    have hm := mono_int_le (monoB H (S r)) hb ht
    rw [x_eq] at u ⊢
    linarith

lemma dsic_seller (H : Hyp G τ) {s r t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (normalizedMechanism G τ).pS (r, t) + s * (1 - (normalizedMechanism G τ).x (r, t)) ≤ (normalizedMechanism G τ).pS (s, t) + s * (1 - (normalizedMechanism G τ).x (s, t)) := by
  have us := seller_util H hs ht
  have nn := seller_int_nonneg H hs ht
  by_cases h0 : hh G τ (S r) (B t) = 0
  · rw [pS_eq (s := r), x_eq r, if_pos h0, h0]
    linarith
  · have ur := seller_util H hr ht
    have e := intervalIntegral.integral_add_adjacent_intervals (iiS H (B t) hr hs)
      (iiS H (B t) hs ht)
    have ha := anti_int_le (antiS H (B t)) hr hs
    simp only [x_eq] at us ur ⊢
    have : (s - r) * hh G τ (S r) (B t) = s * hh G τ (S r) (B t) - r * hh G τ (S r) (B t) := by
      ring
    linarith

/-! ### Measurability -/

noncomputable def clamp (z : ℝ) : ℝ := max 0 (min z 1)

lemma clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
lemma clamp_mem (z : ℝ) : clamp z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma clamp_id {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : clamp z = z := by
  unfold clamp; rw [min_eq_left hz.2, max_eq_right hz.1]

lemma Sc_mono (H : Hyp G τ) : Monotone (fun z => S (clamp z)) :=
  fun _ _ h => S_mono H (clamp_mono h) (clamp_mem _).2
lemma Bc_mono : Monotone (fun z => B (clamp z)) :=
  fun _ _ h => B_mono (clamp_mem _).1 (clamp_mono h)

lemma meas_of_mono {f : ℝ → ℕ} (hf : Monotone f) : Measurable f := by
  apply measurable_to_countable'
  intro k
  apply Set.OrdConnected.measurableSet
  refine ⟨fun x hx y hy z hz => ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at hx hy ⊢
  exact le_antisymm (hy ▸ hf hz.2) (hx ▸ hf hz.1)

noncomputable def PB (G : Grid) (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..t, hh G τ k (buyerIndex G τ (clamp z))
noncomputable def QS (G : Grid) (τ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..t, hh G τ (sellerIndex G τ (clamp z)) m

lemma PB_ii (H : Hyp G τ) (k : ℕ) (a c : ℝ) :
    IntervalIntegrable (fun z => hh G τ k (B (clamp z))) volume a c :=
  Monotone.intervalIntegrable (fun _ _ h => hh_mono_right H k (Bc_mono h))
lemma QS_ii (H : Hyp G τ) (m : ℕ) (a c : ℝ) :
    IntervalIntegrable (fun z => hh G τ (S (clamp z)) m) volume a c :=
  Antitone.intervalIntegrable (fun _ _ h => hh_anti_left H m (Sc_mono H h))

lemma PB_cont (H : Hyp G τ) (k : ℕ) : Continuous (PB G τ k) :=
  intervalIntegral.continuous_primitive (PB_ii H k) 0
lemma QS_cont (H : Hyp G τ) (m : ℕ) : Continuous (QS G τ m) :=
  intervalIntegral.continuous_primitive (QS_ii H m) 0

lemma PB_sub (H : Hyp G τ) (k : ℕ) {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ∫ z in s..b, hh G τ k (B z) = PB G τ k b - PB G τ k s := by
  unfold PB
  rw [intervalIntegral.integral_interval_sub_left (PB_ii H k 0 b) (PB_ii H k 0 s)]
  apply intervalIntegral.integral_congr
  intro z hz
  simp only [clamp_id (uIcc_sub hs hb hz)]

lemma QS_sub (H : Hyp G τ) (m : ℕ) {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ∫ z in s..b, hh G τ (S z) m = QS G τ m b - QS G τ m s := by
  unfold QS
  rw [intervalIntegral.integral_interval_sub_left (QS_ii H m 0 b) (QS_ii H m 0 s)]
  apply intervalIntegral.integral_congr
  intro z hz
  simp only [clamp_id (uIcc_sub hs hb hz)]

noncomputable def FB (G : Grid) (τ : ℝ) (p : (ℕ × ℕ) × (ℝ × ℝ)) : ℝ :=
  if hh G τ p.1.1 p.1.2 = 0 then 0 else
    p.2.2 * hh G τ p.1.1 p.1.2 - (PB G τ p.1.1 p.2.2 - PB G τ p.1.1 p.2.1)
noncomputable def FS (G : Grid) (τ : ℝ) (p : (ℕ × ℕ) × (ℝ × ℝ)) : ℝ :=
  if hh G τ p.1.1 p.1.2 = 0 then 0 else
    p.2.1 * hh G τ p.1.1 p.1.2 + (QS G τ p.1.2 p.2.2 - QS G τ p.1.2 p.2.1)

lemma FB_meas (H : Hyp G τ) : Measurable (FB G τ) := by
  apply measurable_from_prod_countable_right
  intro x
  unfold FB
  refine Measurable.ite (MeasurableSet.const (hh G τ x.1 x.2 = 0)) measurable_const ?_
  have hc := PB_cont H x.1
  show Measurable fun y : ℝ × ℝ => y.2 * hh G τ x.1 x.2 - (PB G τ x.1 y.2 - PB G τ x.1 y.1)
  exact Continuous.measurable (by fun_prop)

lemma FS_meas (H : Hyp G τ) : Measurable (FS G τ) := by
  apply measurable_from_prod_countable_right
  intro x
  unfold FS
  refine Measurable.ite (MeasurableSet.const (hh G τ x.1 x.2 = 0)) measurable_const ?_
  have hc := QS_cont H x.2
  show Measurable fun y : ℝ × ℝ => y.1 * hh G τ x.1 x.2 + (QS G τ x.2 y.2 - QS G τ x.2 y.1)
  exact Continuous.measurable (by fun_prop)

lemma idx_meas (H : Hyp G τ) :
    Measurable (fun p : reportInterval × reportInterval =>
      (((S (clamp p.1), B (clamp p.2)) : ℕ × ℕ), (((p.1 : ℝ), (p.2 : ℝ)) : ℝ × ℝ))) := by
  have h1 : Measurable (fun p : reportInterval × reportInterval => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : reportInterval × reportInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact (((meas_of_mono (Sc_mono H)).comp h1).prodMk ((meas_of_mono Bc_mono).comp h2)).prodMk
    (h1.prodMk h2)

lemma is_mechanism (H : Hyp G τ) : IsMechanism reportInterval (normalizedMechanism G τ) := by
  refine ⟨?_, ?_, ?_, fun s _ b hb => ⟨x_nonneg H s b, x_le_one H hb⟩⟩
  · have : (fun p : reportInterval × reportInterval => (normalizedMechanism G τ).x (p.1, p.2)) =
        (fun q : ℕ × ℕ => hh G τ q.1 q.2) ∘ Prod.fst ∘
          (fun p : reportInterval × reportInterval =>
            (((S (clamp p.1), B (clamp p.2)) : ℕ × ℕ), (((p.1 : ℝ), (p.2 : ℝ)) : ℝ × ℝ))) := by
      funext p
      simp only [Function.comp, x_eq, clamp_id p.1.2, clamp_id p.2.2]
    rw [this]
    exact measurable_of_countable _ |>.comp (measurable_fst.comp (idx_meas H))
  · have : (fun p : reportInterval × reportInterval => (normalizedMechanism G τ).pB (p.1, p.2)) =
        FB G τ ∘ (fun p : reportInterval × reportInterval =>
            (((S (clamp p.1), B (clamp p.2)) : ℕ × ℕ), (((p.1 : ℝ), (p.2 : ℝ)) : ℝ × ℝ))) := by
      funext p
      simp only [Function.comp, FB, pB_eq, clamp_id p.1.2, clamp_id p.2.2,
        PB_sub H _ p.1.2 p.2.2]
    rw [this]
    exact (FB_meas H).comp (idx_meas H)
  · have : (fun p : reportInterval × reportInterval => (normalizedMechanism G τ).pS (p.1, p.2)) =
        FS G τ ∘ (fun p : reportInterval × reportInterval =>
            (((S (clamp p.1), B (clamp p.2)) : ℕ × ℕ), (((p.1 : ℝ), (p.2 : ℝ)) : ℝ × ℝ))) := by
      funext p
      simp only [Function.comp, FS, pS_eq, clamp_id p.1.2, clamp_id p.2.2,
        QS_sub H _ p.1.2 p.2.2]
    rw [this]
    exact (FS_meas H).comp (idx_meas H)

end Sol_MBT

open MoneyBurningTrade.IndependentSurplus in
theorem solution (G : Grid) (hG : IsGrid G) (τ : ℝ)
    (hτ : 0 < τ) (hτgap : τ < minGap G / 2) :
    1 < growthFactor G τ ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ G.n →
      0 < G.q j - G.q (i - 1) - (if 1 < i then τ else 0) -
        (if j < G.n then τ else 0)) ∧
    IsMechanism reportInterval (normalizedMechanism G τ) ∧
    IsDSIC reportInterval (normalizedMechanism G τ) ∧
    IsIR reportInterval (normalizedMechanism G τ) ∧
    IsWBB reportInterval (normalizedMechanism G τ) ∧
    TransferBounds (normalizedMechanism G τ) ∧
    (∀ s ∈ reportInterval, ∀ b ∈ reportInterval,
      (normalizedMechanism G τ).x (s, b) =
        if sellerIndex G τ s < buyerIndex G τ b then
          growthFactor G τ ^ ((buyerIndex G τ b : ℤ) - (sellerIndex G τ s : ℤ) - 1) /
            growthFactor G τ ^ (G.n - 1)
        else 0) ∧
    (∀ s ∈ reportInterval, ∀ b ∈ reportInterval,
      sellerIndex G τ s < buyerIndex G τ b →
      growthFactor G τ ^ (-((G.n : ℤ) - 1)) ≤ (normalizedMechanism G τ).x (s, b)) := by
  have H : Sol_MBT.Hyp G τ := ⟨hG, hτ, hτgap⟩
  have hg := Sol_MBT.g_gt_one H
  refine ⟨hg, ?_, Sol_MBT.is_mechanism H, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hij hj
    rw [Sol_MBT.den_eq H hi hij hj]
    exact Sol_MBT.den_pos H hi hij hj
  · intro b hb t ht r hr
    exact Sol_MBT.dsic_buyer H hb ht hr
  · intro s hs r hr t ht
    exact Sol_MBT.dsic_seller H hs hr ht
  · intro s hs b hb
    have u1 := Sol_MBT.buyer_util H hs hb
    have u2 := Sol_MBT.seller_util H hs hb
    have n1 := Sol_MBT.buyer_int_nonneg H hs hb
    have n2 := Sol_MBT.seller_int_nonneg H hs hb
    constructor <;> linarith
  · intro s hs b hb
    exact Sol_MBT.wbb H hs hb
  · intro s hs b hb
    have u1 := Sol_MBT.buyer_util H hs hb
    have u2 := Sol_MBT.seller_util H hs hb
    have n1 := Sol_MBT.buyer_int_nonneg H hs hb
    have n2 := Sol_MBT.seller_int_nonneg H hs hb
    have x0 := Sol_MBT.x_nonneg H s b
    have x1 := Sol_MBT.x_le_one H (s := s) hb
    have hs' : s ∈ Set.Icc (0:ℝ) 1 := hs
    have hb' : b ∈ Set.Icc (0:ℝ) 1 := hb
    refine ⟨mul_nonneg hs'.1 x0, by linarith, Sol_MBT.wbb H hs hb, by linarith, ?_⟩
    calc b * (normalizedMechanism G τ).x (s, b) ≤ 1 * 1 :=
          mul_le_mul hb'.2 x1 x0 zero_le_one
      _ = 1 := by ring
  · intro s _ b _
    rfl
  · intro s _ b _ hlt
    have hn := hG.1
    show _ ≤ Sol_MBT.hh G τ (sellerIndex G τ s) (buyerIndex G τ b)
    unfold Sol_MBT.hh
    rw [if_pos hlt, div_eq_mul_inv]
    have hgp : 0 < growthFactor G τ := by linarith
    have e : growthFactor G τ ^ (-((G.n : ℤ) - 1)) = (growthFactor G τ ^ (G.n - 1))⁻¹ := by
      rw [zpow_neg, ← zpow_natCast]
      congr 2
      omega
    rw [e]
    exact le_mul_of_one_le_left (inv_nonneg.2 (pow_pos hgp _).le)
      (one_le_zpow₀ hg.le (by omega))
