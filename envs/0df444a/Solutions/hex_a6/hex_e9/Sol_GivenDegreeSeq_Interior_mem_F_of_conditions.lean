-- Prove2me | solution 1 for GivenDegreeSeq.Interior.mem_F_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:33:42.816003+00:00
-- url     : https://prove2.me/submissions/ff86ffea-c2ef-48e8-99ec-4ec6eb569945

import Mathlib
import Definitions.hex_59.hex_5d.Def_GivenDegreeSeq_Interior_ScalingLimit
import Theorems.hex_48.hex_56.Thm_GivenDegreeSeq_Interior_erdos_gallai
import Theorems.hex_e1.hex_76.Thm_GivenDegreeSeq_Interior_gf_continuousOn

open GivenDegreeSeq.Interior

lemma gds_sum_lt {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n) (g : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), g i
      = ∑ i ∈ Finset.range k, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then g i else 0) n,
    ← Finset.sum_filter]
  congr 1; ext i; simp; omega

lemma gds_sum_ge {M : Type*} [AddCommMonoid M] {n k : ℕ} (g : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), g i
      = ∑ i ∈ Finset.range (n - k), g (k + i) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then g i else 0) n,
    ← Finset.sum_filter, ← Finset.sum_Ico_eq_sum_range]
  congr 1; ext i; simp; omega

lemma gds_scaled_anti {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc 0 1)) {n : ℝ} (hn : 0 < n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ n) :
    AntitoneOn (fun s => g (s / n)) (Set.Icc a b) := by
  intro u hu v hv huv
  have mem : ∀ w ∈ Set.Icc a b, w / n ∈ Set.Icc (0 : ℝ) 1 := fun w hw =>
    ⟨div_nonneg (ha.trans hw.1) hn.le, (div_le_one hn).2 (hw.2.trans hb)⟩
  exact hg (mem u hu) (mem v hv) (div_le_div_of_nonneg_right huv hn.le)

lemma gds_left_sum {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc 0 1)) {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, g (((i : ℝ) + 1) / n) ≤ n * ∫ y in (0 : ℝ)..(k / n), g y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hh := (gds_scaled_anti hg hn' (a := 0) (b := 0 + k) le_rfl (by linarith)).sum_le_integral
  rw [intervalIntegral.integral_comp_div _ hn'.ne'] at hh
  simpa using hh

lemma gds_right_sum {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g y) (h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y ≤ 1)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    n * (∫ y in ((k : ℝ) / n)..1, g y) - 1
      ≤ ∑ i ∈ Finset.range (n - k), g ((((k + i : ℕ) : ℝ) + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (k : ℝ) + ((n - k : ℕ) : ℝ) = n := by push_cast [Nat.cast_sub hk]; ring
  have hh := (gds_scaled_anti hg hn' (a := k) (b := k + ((n - k : ℕ) : ℝ))
    (Nat.cast_nonneg k) hkn.le).integral_le_sum
  rw [intervalIntegral.integral_comp_div _ hn'.ne', hkn, div_self hn'.ne'] at hh
  have tel := Finset.sum_range_sub' (fun i : ℕ => g (((k : ℝ) + i) / n)) (n - k)
  have e1 : ∀ i : ℕ, g (((k : ℝ) + ((i + 1 : ℕ) : ℝ)) / n) = g ((((k + i : ℕ) : ℝ) + 1) / n) := by
    intro i; push_cast; ring_nf
  simp only [Finset.sum_sub_distrib] at tel
  simp only [Nat.cast_add, Nat.cast_one] at e1 tel ⊢
  have hk1 : g (((k : ℝ) + 0) / n) ≤ 1 := by
    apply h1; rw [add_zero]
    exact ⟨div_nonneg (Nat.cast_nonneg k) hn'.le,
      (div_le_one hn').2 (by exact_mod_cast hk)⟩
  have hn1 : 0 ≤ g (((k : ℝ) + ((n - k : ℕ) : ℝ)) / n) := by
    apply h0; rw [hkn, div_self hn'.ne']; exact ⟨zero_le_one, le_rfl⟩
  have e2 : ∑ i ∈ Finset.range (n - k), g (((k : ℝ) + ((i : ℝ) + 1)) / n)
      = ∑ i ∈ Finset.range (n - k), g (((k : ℝ) + i + 1) / n) := by
    congr 1; ext i; ring_nf
  rw [smul_eq_mul] at hh
  linarith

lemma gds_floor {y : ℝ} (hy : 0 ≤ y) :
    (((2 * ⌊y / 2⌋₊ : ℕ)) : ℝ) ≤ y ∧ y - 2 < (((2 * ⌊y / 2⌋₊ : ℕ)) : ℝ) := by
  have h1 := Nat.floor_le (div_nonneg hy (by norm_num : (0 : ℝ) ≤ 2))
  have h2 := Nat.lt_floor_add_one (y / 2)
  push_cast
  constructor <;> linarith

lemma gds_err {a y n : ℝ} (hn : 0 < n) (h1 : a ≤ n * y) (h2 : n * y - 2 < a) :
    |a / n - y| ≤ 2 / n := by
  have : a / n - y = (a - n * y) / n := by field_simp
  rw [this, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [abs_le]; constructor <;> linarith

theorem solution (f : ℝ → ℝ) (hf : InDprime f)
    (h₁ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₂ < 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, c₁ ≤ f x ∧ f x ≤ c₂)
    (h₂ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < Gf f x) :
    f ∈ setF := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := h₁
  have hanti := hf.1
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc12 : c₁ ≤ c₂ := (hc 0 h0).1.trans (hc 0 h0).2
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := c₁ / 2) (b := 1)).exists_isMinOn
    ⟨1, ⟨by linarith, le_rfl⟩⟩
    ((gf_continuousOn f hf).mono (Set.Icc_subset_Icc (by linarith) le_rfl))
  have hδ : 0 < Gf f x₀ := h₂ x₀ ⟨by linarith [hx₀.1], hx₀.2⟩
  have hGf : ∀ x ∈ Set.Icc (c₁ / 2) 1, Gf f x₀ ≤ Gf f x := fun x hx => hmin hx
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ → ℝ, ∀ n i, t n i = if i = 0 then 0 else ((i : ℝ) + 1) / n :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → ℕ, ∀ n i, A n i = 2 * ⌊(n : ℝ) * f (t n i) / 2⌋₊ :=
    ⟨_, fun _ _ => rfl⟩
  have ht_mem : ∀ n i, i < n → t n i ∈ Set.Icc (0 : ℝ) 1 := by
    intro n i hi
    rw [ht]; split_ifs
    · exact h0
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
      exact ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hi)⟩
  have hA_bd : ∀ n i, i < n →
      (A n i : ℝ) ≤ n * f (t n i) ∧ n * f (t n i) - 2 < (A n i : ℝ) := by
    intro n i hi
    rw [hA]
    exact gds_floor (mul_nonneg (Nat.cast_nonneg n) (hc₁.le.trans (hc _ (ht_mem n i hi)).1))
  have hA_anti : ∀ n, Antitone (fun i : Fin n => A n i) := by
    intro n i j hij
    have hij' : (i : ℕ) ≤ j := hij
    simp only [hA]
    apply Nat.mul_le_mul_left
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply hanti (ht_mem n i i.2) (ht_mem n j j.2)
    rw [ht, ht]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (ht_mem n j j.2).1.trans (le_of_eq (by rw [ht, if_neg h2]))
    · omega
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have : (i : ℝ) ≤ j := by exact_mod_cast hij'
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 + 1 / (1 - c₂) + 4 / c₁ + 5 / Gf f x₀)
  have hpos1 : 0 < 1 / (1 - c₂) := by apply div_pos one_pos; linarith
  have hpos2 : 0 < 4 / c₁ := by positivity
  have hpos3 : 0 < 5 / Gf f x₀ := by positivity
  have hbig : ∀ n : ℕ, N ≤ n →
      2 ≤ n ∧ 1 < (n : ℝ) * (1 - c₂) ∧ 4 < (n : ℝ) * c₁ ∧ 5 < (n : ℝ) * Gf f x₀ := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (2 : ℝ) < n := by linarith
      exact_mod_cast this.le
    · rw [← div_lt_iff₀ (by linarith)]; linarith
    · rw [← div_lt_iff₀ hc₁]; linarith
    · rw [← div_lt_iff₀ hδ]; linarith
  have hgraphic : ∀ n : ℕ, N ≤ n → IsGraphic (fun i : Fin n => A n i) := by
    intro n hn
    obtain ⟨hn2, hb1, hb2, hb3⟩ := hbig n hn
    have hnpos : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    refine (erdos_gallai n _ (hA_anti n)).2 ⟨Finset.even_sum _ (fun i _ => by
      rw [hA]; exact even_two_mul _), fun k hk1 hkn => ?_⟩
    have e1 := gds_sum_lt (M := ℕ) (n := n) hkn (fun i => A n i)
    have e2 := gds_sum_ge (M := ℕ) (n := n) (k := k) (fun i => min (A n i) k)
    rw [e1, e2, ← Nat.cast_le (α := ℝ)]
    push_cast [Nat.cast_sub hk1]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    by_cases hsmall : (k : ℝ) ≤ c₁ * n - 2
    · have hge : ∀ i, i < n → (k : ℝ) ≤ A n i := by
        intro i hi
        have := (hA_bd n i hi).2
        have := mul_le_mul_of_nonneg_left (hc _ (ht_mem n i hi)).1 hn'.le
        linarith
      have hR : ∑ i ∈ Finset.range (n - k), min ((A n (k + i) : ℝ)) k
          = ((n : ℝ) - k) * k := by
        rw [Finset.sum_congr rfl (g := fun _ => (k : ℝ)), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_sub hkn]
        intro i hi
        rw [Finset.mem_range] at hi
        exact min_eq_right (hge _ (by omega))
      have hL : ∑ i ∈ Finset.range k, (A n i : ℝ) ≤ ∑ i ∈ Finset.range k, (n : ℝ) * c₂ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have hi' : i < n := by omega
        exact (hA_bd n i hi').1.trans
          (mul_le_mul_of_nonneg_left (hc _ (ht_mem n i hi')).2 hn'.le)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hL
      rw [hR]
      have : (k : ℝ) * (n * c₂) ≤ k * (n - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      nlinarith
    · replace hsmall := not_le.1 hsmall
      set x : ℝ := (k : ℝ) / n with hx
      have hxn : x * n = k := by rw [hx]; field_simp
      have hx1 : x ∈ Set.Icc (c₁ / 2) 1 := by
        constructor
        · rw [hx, le_div_iff₀ hn']; linarith
        · rw [hx, div_le_one hn']; exact hkn'
      have hG : Gf f x₀ ≤ (∫ y in x..1, min (f y) x) + x ^ 2 - ∫ y in (0 : ℝ)..x, f y :=
        hGf x hx1
      -- left side
      have hL : ∑ i ∈ Finset.range k, (A n i : ℝ)
          ≤ ∑ i ∈ Finset.range k, ((n : ℝ) * f (((i : ℝ) + 1) / n) + if i = 0 then (n : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have hi' : i < n := by omega
        have hb := (hA_bd n i hi').1
        rw [ht] at hb
        split_ifs at hb ⊢ with h
        · subst h
          have := (hc 0 h0).2
          have hm : ((0 : ℝ) + 1) / n ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hn').2 (by rw [zero_add]; exact_mod_cast hnpos)⟩
          have := (hc _ hm).1
          have : (n : ℝ) * f 0 ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith) hn'.le
          have : 0 ≤ (n : ℝ) * f ((0 + 1) / n) := mul_nonneg hn'.le (by linarith)
          push_cast
          linarith
        · linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.range k) 0,
        if_pos (Finset.mem_range.2 (by omega))] at hL
      have hL2 := gds_left_sum hanti hnpos hkn
      rw [← hx] at hL2
      -- right side
      have hgA : AntitoneOn (fun y => min (f y) x) (Set.Icc 0 1) :=
        fun a ha b hb hab => min_le_min_right x (hanti ha hb hab)
      have hx0 : 0 ≤ x := by linarith [hx1.1]
      have hR2 := gds_right_sum hgA
        (fun y hy => le_min (hc₁.le.trans (hc y hy).1) hx0)
        (fun y _ => (min_le_right _ _).trans hx1.2) hnpos hkn
      rw [← hx] at hR2
      have hR : ∑ i ∈ Finset.range (n - k), ((n : ℝ) * min (f ((((k + i : ℕ) : ℝ) + 1) / n)) x - 2)
          ≤ ∑ i ∈ Finset.range (n - k), min ((A n (k + i) : ℝ)) k := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have hb := (hA_bd n (k + i) (by omega)).2
        rw [ht, if_neg (by omega)] at hb
        apply le_min
        · have := mul_le_mul_of_nonneg_left
            (min_le_left (f ((((k + i : ℕ) : ℝ) + 1) / n)) x) hn'.le
          push_cast at hb this ⊢
          linarith
        · have := mul_le_mul_of_nonneg_left
            (min_le_right (f ((((k + i : ℕ) : ℝ) + 1) / n)) x) hn'.le
          linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_sub hkn] at hR
      have hsq : (n : ℝ) ^ 2 * x ^ 2 = (k : ℝ) ^ 2 := by rw [← hxn]; ring
      have key := mul_le_mul_of_nonneg_left hG (sq_nonneg (n : ℝ))
      have h5 : 5 * (n : ℝ) < n ^ 2 * Gf f x₀ := by nlinarith
      have hL3 := mul_le_mul_of_nonneg_left hL2 hn'.le
      have hR3 := mul_le_mul_of_nonneg_left hR2 hn'.le
      linarith
  have herr : ∀ n : ℕ, N ≤ n → ∀ d : (n : ℕ) → Fin n → ℕ, (d n = fun i : Fin n => A n i) →
      0 ≤ scalingError d f n ∧ scalingError d f n ≤ 8 / n := by
    intro n hn d hd
    obtain ⟨hn2, -, -, -⟩ := hbig n hn
    have hnpos : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    unfold scalingError
    rw [dif_pos hnpos, hd]
    simp only
    refine ⟨by positivity, ?_⟩
    have hb0 := hA_bd n 0 hnpos
    rw [ht, if_pos rfl] at hb0
    have t1 := gds_err hn' hb0.1 hb0.2
    have hb1 := hA_bd n (n - 1) (by omega)
    rw [ht, if_neg (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel,
      div_self hn'.ne'] at hb1
    have t2 := gds_err hn' hb1.1 hb1.2
    have hsum : ∑ i : Fin n, |(A n i : ℝ) / n - f (((i : ℕ) + 1 : ℝ) / n)| ≤ 4 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => |(A n i : ℝ) / n - f (((i : ℝ) + 1) / n)|) n]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range m, |(A (m + 1) (i + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)
          - f ((((i + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ ∑ i ∈ Finset.range m, 2 / ((m + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have hb := hA_bd (m + 1) (i + 1) (by omega)
        rw [ht, if_neg (by omega)] at hb
        exact gds_err hn' hb.1 hb.2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hrest
      have hm : (m : ℝ) * (2 / ((m + 1 : ℕ) : ℝ)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hn']; push_cast; linarith
      have hm1 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
      have hmem : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hnpos)⟩
      have hf1 := hc _ hmem
      have hf0 := hc 0 h0
      have hA0 : |(A (m + 1) 0 : ℝ) / ((m + 1 : ℕ) : ℝ)
          - f ((((0 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ 2 := by
        rw [hm1]
        have h2n : 2 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hn']; exact_mod_cast hn2
        have := abs_sub_le ((A (m + 1) 0 : ℝ) / ((m + 1 : ℕ) : ℝ)) (f 0) (f (1 / ((m + 1 : ℕ) : ℝ)))
        have : |f 0 - f (1 / ((m + 1 : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith
      linarith
    have : 1 / (n : ℝ) * ∑ i : Fin n, |(A n i : ℝ) / n - f (((i : ℕ) + 1 : ℝ) / n)| ≤ 4 / n := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsum hn'.le
    have e8 : (8 : ℝ) / n = 2 / n + 2 / n + 4 / n := by ring
    rw [e8]
    linarith
  let d : (n : ℕ) → Fin n → ℕ := fun n =>
    if IsGraphic (fun i : Fin n => A n i) then (fun i => A n i) else 0
  refine ⟨hf, d, fun n => ?_, hanti, ?_⟩
  · by_cases h : IsGraphic (fun i : Fin n => A n i)
    · simp only [d, if_pos h]; exact ⟨hA_anti n, h⟩
    · simp only [d, if_neg h]
      exact ⟨fun _ _ _ => le_rfl, ⊥, fun i => by simp⟩
  · apply squeeze_zero' (Filter.eventually_atTop.2 ⟨N, fun n hn => (herr n hn d (by
      simp only [d, if_pos (hgraphic n hn)])).1⟩)
      (Filter.eventually_atTop.2 ⟨N, fun n hn => (herr n hn d (by
      simp only [d, if_pos (hgraphic n hn)])).2⟩)
    exact tendsto_const_div_atTop_nhds_zero_nat 8
