-- Prove2me | solution 1 for ContinualCounting.lemma_6_psi_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:13:44.375648+00:00
-- url     : https://prove2.me/submissions/184255c9-8245-4a97-add6-ff3bc31f2ae4

import Mathlib
import Definitions.hex_9f.hex_20.Def_ContinualCounting_psi

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace CCPsi
open ContinualCounting

/-- The index of the ancestor of leaf `i` at depth `k`. -/
def G (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) : ℕ := i.val / 2 ^ (h - k)

/-- The magnitude of `ψ^i_u` for `u` at depth `k`. -/
noncomputable def cc (h k : ℕ) : ℝ := (2 : ℝ) ^ (-((h : ℝ) / 2 - ((k / 2 : ℕ) : ℝ)) / 2)

lemma G_comp (h : ℕ) (i : Fin (2 ^ h)) (k k' : ℕ) (hk : k ≤ k') (hk' : k' ≤ h) :
    G h i k' / 2 ^ (k' - k) = G h i k := by
  unfold G
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

lemma G_succ (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) (hk : k < h) :
    G h i k = G h i (k + 1) / 2 := by
  have := G_comp h i k (k + 1) (by omega) (by omega)
  rw [show k + 1 - k = 1 by omega, pow_one] at this
  exact this.symm

lemma G_zero (h : ℕ) (i : Fin (2 ^ h)) : G h i 0 = 0 := by
  unfold G
  rw [Nat.sub_zero]
  exact Nat.div_eq_of_lt i.isLt

lemma G_top (h : ℕ) (i : Fin (2 ^ h)) : G h i h = i.val := by
  unfold G
  simp

lemma G_lt (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) (hk : k ≤ h) : G h i k < 2 ^ k := by
  unfold G
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rw [show k + (h - k) = h by omega]
  exact i.isLt

lemma psi_eval (h : ℕ) (i : Fin (2 ^ h)) (k m : ℕ) (hk : k < h) :
    psi h i (some (k, m)) =
      if m = G h i k then (if G h i (k + 1) % 2 = 0 then -cc h k else cc h k) else 0 := by
  have hk1 : k + 1 ≤ h := hk
  have h1 := G_succ h i k hk
  have hx : G h i (k + 1) = i.val / 2 ^ (h - (k + 1)) := rfl
  simp only [psi, IsUnder, left, right, cc, hk1, true_and]
  by_cases hm : m = G h i k
  · rw [if_pos hm]
    rcases Nat.mod_two_eq_zero_or_one (G h i (k + 1)) with hp | hp
    · rw [if_pos hp, if_pos (show i.val / 2 ^ (h - (k + 1)) = 2 * m by omega)]
    · rw [if_neg (show ¬ (G h i (k + 1) % 2 = 0) by omega),
        if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m) by omega),
        if_pos (show i.val / 2 ^ (h - (k + 1)) = 2 * m + 1 by omega)]
  · rw [if_neg hm, if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m) by omega),
      if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m + 1) by omega)]

lemma leaf_bits (h : ℕ) (s : Fin (h / 2) → Bool) (i : Fin (2 ^ h)) (hi : i ∈ leavesTs h s) :
    ∀ j : Fin (h / 2), 2 * j.val + 2 ≤ h →
      (i.val / 2 ^ (h - (2 * j.val + 2))) % 2 = (if s j then 1 else 0) := by
  unfold leavesTs at hi
  rw [Finset.mem_filter] at hi
  exact hi.2.2

lemma sum_out (h : ℕ) (hev : h % 2 = 0) (s : Fin (h / 2) → Bool) (i : Fin (2 ^ h))
    (hi : i ∈ leavesTs h s)
    (F : Node → ℝ) (hF : ∀ u : Node, u.1 < h → u.2 ≠ G h i u.1 → F u = 0) :
    ∑ u ∈ outputNodes h s, F u = ∑ d ∈ Finset.range (h / 2), F (2 * d, G h i (2 * d)) := by
  have hinj : Set.InjOn (fun d : ℕ => ((2 * d, G h i (2 * d)) : Node))
      (Finset.range (h / 2) : Set ℕ) := by
    intro a _ b _ hab
    have := congrArg Prod.fst hab
    simp only at this
    omega
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset
  · intro u hu
    simp only [Finset.mem_image, Finset.mem_range] at hu
    obtain ⟨d, hd, rfl⟩ := hu
    have hbits := leaf_bits h s i hi
    have hlt := G_lt h i (2 * d) (by omega)
    have hpow : 2 ^ (2 * d) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    show _ ∈ outputNodes h s
    rw [outputNodes, Finset.mem_filter, nodes, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range]
    simp only [InTs, IsNode]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, hlt⟩, ⟨⟨by omega, hlt⟩, ?_⟩, ⟨d, rfl⟩, by omega⟩
    intro j hj
    have hb := hbits j (by omega)
    rw [G_comp h i (2 * j.val + 2) (2 * d) hj (by omega)]
    exact hb
  · intro u hu hnot
    rw [outputNodes, Finset.mem_filter] at hu
    obtain ⟨_, _, ⟨t, ht⟩, hlt⟩ := hu
    apply hF u hlt
    intro heq
    apply hnot
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨t, by omega, ?_⟩
    rw [← ht, ← heq]

lemma geo (e : ℕ) : ∑ d ∈ Finset.range e, (2 : ℝ) ^ d = 2 ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem main {h : ℕ} (hh : Even h) (s : Fin (h / 2) → Bool) :
    (∀ i ∈ leavesTs h s, attackInner h s (psi h i) (psi h i) = 1) ∧
    (∀ i ∈ leavesTs h s, ∀ j ∈ leavesTs h s, i ≠ j →
      attackInner h s (psi h i) (psi h j) = 0) := by
  obtain ⟨n, hn⟩ := hh
  have hn2 : h / 2 = n := by omega
  have hR : (h : ℝ) = 2 * n := by rw [hn]; push_cast; ring
  have hdum : ∀ i j : Fin (2 ^ h), psi h i none * psi h j none = 1 / 2 ^ n := by
    intro i j
    simp only [psi]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hR,
      show -(2 * (n : ℝ)) / 4 + -(2 * (n : ℝ)) / 4 = -(n : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hcc : ∀ d : ℕ, cc h (2 * d) * cc h (2 * d) = 2 ^ d / 2 ^ n := by
    intro d
    simp only [cc]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hR,
      show (2 * d) / 2 = d by omega,
      show -(2 * (n : ℝ) / 2 - (d : ℝ)) / 2 + -(2 * (n : ℝ) / 2 - (d : ℝ)) / 2
        = (d : ℝ) - n by ring,
      Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  have hexp : ∀ i j : Fin (2 ^ h), i ∈ leavesTs h s →
      attackInner h s (psi h i) (psi h j) = 1 / 2 ^ n +
        ∑ d ∈ Finset.range n,
          psi h i (some (2 * d, G h i (2 * d))) * psi h j (some (2 * d, G h i (2 * d))) := by
    intro i j hi
    unfold attackInner
    rw [Finset.sum_insertNone, hdum, ← hn2]
    congr 1
    apply sum_out h (by omega) s i hi (fun u => psi h i (some u) * psi h j (some u))
    rintro ⟨k, m⟩ hk hm
    simp only at hk hm ⊢
    rw [psi_eval h i k m hk, if_neg hm, zero_mul]
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [hexp i i hi]
    have hpt : ∀ d ∈ Finset.range n,
        psi h i (some (2 * d, G h i (2 * d))) * psi h i (some (2 * d, G h i (2 * d)))
          = 2 ^ d / 2 ^ n := by
      intro d hd
      rw [Finset.mem_range] at hd
      rw [psi_eval h i _ _ (by omega), if_pos rfl, ← hcc d]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, geo]
    field_simp
    ring
  · intro i hi j hj hij
    have hE0 : G h i 0 = G h j 0 := by rw [G_zero, G_zero]
    have hEh : G h i h ≠ G h j h := by
      rw [G_top, G_top]; exact fun e => hij (Fin.ext e)
    have hh0 : h ≠ 0 := by rintro rfl; exact hEh hE0
    have hex : ∃ k, G h i (k + 1) ≠ G h j (k + 1) := by
      refine ⟨h - 1, ?_⟩
      rw [show h - 1 + 1 = h by omega]; exact hEh
    classical
    set D := Nat.find hex with hD
    have hDne : G h i (D + 1) ≠ G h j (D + 1) := Nat.find_spec hex
    have hDle : D + 1 ≤ h := by
      have := Nat.find_min' hex (m := h - 1) (by rw [show h - 1 + 1 = h by omega]; exact hEh)
      omega
    have hbelow : ∀ k, k ≤ D → G h i k = G h j k := by
      intro k hk
      rcases k with _ | k
      · exact hE0
      · have := Nat.find_min hex (show k < D by omega)
        push Not at this
        exact this
    have habove : ∀ k, D < k → k ≤ h → G h i k ≠ G h j k := by
      intro k hk hkh heq
      apply hDne
      rw [← G_comp h i (D + 1) k (by omega) hkh, ← G_comp h j (D + 1) k (by omega) hkh, heq]
    have hDeven : D % 2 = 0 := by
      by_contra hodd
      have ht : D / 2 < h / 2 := by omega
      have bi := leaf_bits h s i hi ⟨D / 2, ht⟩ (by simp only; omega)
      have bj := leaf_bits h s j hj ⟨D / 2, ht⟩ (by simp only; omega)
      simp only at bi bj
      have hDD : 2 * (D / 2) + 2 = D + 1 := by omega
      rw [hDD] at bi bj
      have gi := G_succ h i D (by omega)
      have gj := G_succ h j D (by omega)
      have e := hbelow D le_rfl
      change (G h i (D + 1)) % 2 = _ at bi
      change (G h j (D + 1)) % 2 = _ at bj
      rw [← bj] at bi
      omega
    set e := D / 2 with he
    have hDe : D = 2 * e := by omega
    have hen : e < n := by omega
    have hpt : ∀ d ∈ Finset.range n,
        psi h i (some (2 * d, G h i (2 * d))) * psi h j (some (2 * d, G h i (2 * d)))
          = if d < e then 2 ^ d / 2 ^ n else if d = e then -(2 ^ d / 2 ^ n) else 0 := by
      intro d hd
      rw [Finset.mem_range] at hd
      rw [psi_eval h i _ _ (by omega), psi_eval h j _ _ (by omega), if_pos rfl, ← hcc d]
      have gi := G_succ h i (2 * d) (by omega)
      have gj := G_succ h j (2 * d) (by omega)
      rcases lt_trichotomy d e with hlt | heq | hgt
      · have e0 := hbelow (2 * d) (by omega)
        have e1 := hbelow (2 * d + 1) (by omega)
        rw [if_pos hlt, if_pos e0, e1]
        split_ifs <;> ring
      · have e0 := hbelow (2 * d) (by omega)
        have e1 : G h i (2 * d + 1) ≠ G h j (2 * d + 1) := by
          rw [show 2 * d + 1 = D + 1 by omega]; exact hDne
        rw [if_neg (show ¬ d < e by omega), if_pos heq, if_pos e0]
        split_ifs <;> first | (exfalso; omega) | ring
      · have e0 := habove (2 * d) (by omega) (by omega)
        rw [if_neg (show ¬ d < e by omega), if_neg (show ¬ d = e by omega), if_neg e0, mul_zero]
    rw [hexp i j hi, Finset.sum_congr rfl hpt,
      ← Finset.sum_range_add_sum_Ico _ (show e + 1 ≤ n by omega),
      Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (s := Finset.Ico (e + 1) n)]
    · rw [if_neg (lt_irrefl _), if_pos rfl]
      rw [Finset.sum_congr rfl (g := fun d => (2 : ℝ) ^ d / 2 ^ n)]
      · rw [← Finset.sum_div, geo]
        field_simp
        ring
      · intro d hd
        rw [Finset.mem_range] at hd
        rw [if_pos hd]
    · intro d hd
      rw [Finset.mem_Ico] at hd
      rw [if_neg (show ¬ d < e by omega), if_neg (show ¬ d = e by omega)]

end CCPsi

open ContinualCounting in
theorem solution {h : ℕ} (hh : Even h) (s : Fin (h / 2) → Bool) :
    (∀ i ∈ leavesTs h s, attackInner h s (psi h i) (psi h i) = 1) ∧
    (∀ i ∈ leavesTs h s, ∀ j ∈ leavesTs h s, i ≠ j →
      attackInner h s (psi h i) (psi h j) = 0) :=
  CCPsi.main hh s

#print axioms solution
