-- Prove2me | solution 1 for ReLUSynth.Boolean.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:06:13.290329+00:00
-- url     : https://prove2.me/submissions/7e64f70b-e9d2-4c10-a4e4-09021d37a7e7

import Mathlib
import Definitions.hex_cf.hex_61.Def_ReLUSynth_Boolean_Calibrated

open ReLUSynth.Boolean

namespace L47

def Wt (r : ℕ) (y : Fin r × Fin 3 → Bool) : ℕ := ∑ p : Fin r × Fin 3, 2 ^ p.1.val * (if y p then 1 else 0)

theorem qt_eq (r : ℕ) (y) : queryTarget r y = decide (2 ^ r - 1 ≤ Wt r y) := rfl

theorem Wt_ind (r : ℕ) (B : Finset (Fin r × Fin 3)) :
    Wt r (fun p => decide (p ∈ B)) = ∑ p ∈ B, 2 ^ p.1.val := by
  unfold Wt; simp [Finset.sum_ite_mem]

theorem geom (k : ℕ) : ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k, Nat.geomSum_eq le_rfl]
  simp

theorem total (r : ℕ) : ∑ p : Fin r × Fin 3, 2 ^ p.1.val = 3 * (2 ^ r - 1) := by
  rw [Fintype.sum_prod_type]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, geom]

theorem pow_le_top (r : ℕ) (i : Fin r) : 2 * 2 ^ i.val ≤ 2 ^ r := by
  have := i.isLt
  calc 2 * 2 ^ i.val = 2 ^ (i.val + 1) := by ring
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) this

theorem part3 (r : ℕ) (hr : 2 ≤ r) : queryTarget r (fun _ => false) = false := by
  unfold queryTarget; have : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  simp; omega

theorem part4 (r : ℕ) (hr : 2 ≤ r) (p : Fin r × Fin 3) :
    queryTarget r (fun p' => decide (p' = p)) = false := by
  have h := Wt_ind r {p}
  simp only [Finset.mem_singleton, Finset.sum_singleton] at h
  rw [qt_eq, h]
  have := pow_le_top r p.1
  have : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  simp; omega

theorem part5 (r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin r × Fin 3)) (hS : S.card ≤ 2) :
    queryTarget r (fun p => decide (p ∉ S)) = true := by
  have h1 : Wt r (fun p => decide (p ∉ S)) = ∑ p ∈ Finset.univ \ S, 2 ^ p.1.val := by
    rw [← Wt_ind]; congr 1; funext p; simp
  have h2 := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := fun p : Fin r × Fin 3 => 2 ^ p.1.val)
    (Finset.subset_univ _)
  rw [total] at h2
  have h3 : ∑ p ∈ S, 2 ^ p.1.val ≤ S.card * 2 ^ (r - 1) := by
    have := Finset.sum_le_card_nsmul S (fun p : Fin r × Fin 3 => 2 ^ p.1.val) (2 ^ (r-1))
      (fun p _ => Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using this
  have h4 : 2 * 2 ^ (r - 1) = 2 ^ r := by
    rw [← pow_succ']; congr 1; omega
  have h5 : 1 ≤ 2 ^ (r-1) := Nat.one_le_two_pow
  rw [qt_eq, h1]
  have : S.card * 2 ^ (r - 1) ≤ 2 * 2 ^ (r-1) := Nat.mul_le_mul_right _ hS
  simp; omega

theorem part6 (r : ℕ) (p : Fin r × Fin 3) : ∃ y : Fin r × Fin 3 → Bool,
    queryTarget r (Function.update y p false) ≠ queryTarget r (Function.update y p true) := by
  obtain ⟨i, γ⟩ := p
  let γ' : Fin 3 := γ + 1
  have hγ : γ' ≠ γ := by fin_cases γ <;> decide
  let B : Finset (Fin r × Fin 3) := (Finset.univ.erase i).image (fun i' => (i', γ'))
  refine ⟨fun p => decide (p ∈ B), ?_⟩
  have hnot : (i, γ) ∉ B := by simp [B]
  have e1 : Function.update (fun p => decide (p ∈ B)) (i, γ) false = fun p => decide (p ∈ B) := by
    rw [Function.update_eq_self_iff]; simp [hnot]
  have e2 : Function.update (fun p => decide (p ∈ B)) (i, γ) true =
      fun p => decide (p ∈ insert (i, γ) B) := by
    funext p; simp only [Function.update_apply, Finset.mem_insert]; split_ifs with h <;> simp [h]
  have hB : ∑ p ∈ B, 2 ^ p.1.val = ∑ i' ∈ Finset.univ.erase i, 2 ^ i'.val := by
    rw [Finset.sum_image]; intro a _ b _ h; simpa using h
  have hB2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r)) (fun i' => 2 ^ i'.val) (Finset.mem_univ i)
  rw [geom] at hB2
  rw [e1, e2, qt_eq, qt_eq, Wt_ind, Wt_ind, Finset.sum_insert hnot, hB]
  simp only [ne_eq, decide_eq_decide]
  have : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
  omega


theorem relu_D (l p q : ℝ) :
    (0 ≤ p → 0 ≤ q → 0 ≤ Net.relu (l + p + q) - Net.relu (l + p) - Net.relu (l + q) + Net.relu l) ∧
    (p ≤ 0 → q ≤ 0 → 0 ≤ Net.relu (l + p + q) - Net.relu (l + p) - Net.relu (l + q) + Net.relu l) ∧
    (0 ≤ p → q ≤ 0 → Net.relu (l + p + q) - Net.relu (l + p) - Net.relu (l + q) + Net.relu l ≤ 0) ∧
    (p ≤ 0 → 0 ≤ q → Net.relu (l + p + q) - Net.relu (l + p) - Net.relu (l + q) + Net.relu l ≤ 0) := by
  unfold Net.relu
  refine ⟨fun hp hq => ?_, fun hp hq => ?_, fun hp hq => ?_, fun hp hq => ?_⟩ <;>
  rcases le_total 0 (l + p + q) with h1 | h1 <;>
  rcases le_total 0 (l + p) with h2 | h2 <;>
  rcases le_total 0 (l + q) with h3 | h3 <;>
  rcases le_total 0 l with h4 | h4 <;>
  simp only [max_eq_right, max_eq_left, h1, h2, h3, h4] <;> linarith

noncomputable def Dq (l p q : ℝ) : ℝ := Net.relu (l + p + q) - Net.relu (l + p) - Net.relu (l + q) + Net.relu l

theorem D_prod (l₁ l₂ p q : ℝ) : 0 ≤ Dq l₁ p q * Dq l₂ p q := by
  unfold Dq
  have A := relu_D l₁ p q
  have B := relu_D l₂ p q
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · exact mul_nonneg (A.1 hp hq) (B.1 hp hq)
  · exact mul_nonneg_of_nonpos_of_nonpos (A.2.2.1 hp hq) (B.2.2.1 hp hq)
  · exact mul_nonneg_of_nonpos_of_nonpos (A.2.2.2 hp hq) (B.2.2.2 hp hq)
  · exact mul_nonneg (A.2.1 hp hq) (B.2.1 hp hq)

theorem Dq_absurd (l₁ l₂ p q a : ℝ) (h1 : 1 = a * Dq l₁ p q) (h2 : -1 = a * Dq l₂ p q) : False := by
  have hD := D_prod l₁ l₂ p q
  have e : (a * Dq l₁ p q) * (a * Dq l₂ p q) = (a * a) * (Dq l₁ p q * Dq l₂ p q) := by ring
  rw [← h1, ← h2] at e
  nlinarith [mul_nonneg (mul_self_nonneg a) hD]

theorem lin_upd {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (x : ι → Bool) (s t : ι)
    (hst : s ≠ t) (a b : Bool) :
    ∑ p, f p * bitR (Function.update (Function.update x s a) t b p) =
      ∑ p, f p * bitR (Function.update (Function.update x s false) t false p) +
        f s * bitR a + f t * bitR b := by
  have : ∀ p, f p * bitR (Function.update (Function.update x s a) t b p) =
      f p * bitR (Function.update (Function.update x s false) t false p) +
        (if p = s then f s * bitR a else 0) + (if p = t then f t * bitR b else 0) := by
    intro p
    simp only [Function.update_apply]
    by_cases h1 : p = t
    · subst h1; simp [Ne.symm hst, bitR]
    · by_cases h2 : p = s
      · subst h2; simp [h1, bitR]
      · simp [h1, h2]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem md_rep {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (c₀ a s₀ : ℝ)
    (ℓ v : ι → ℝ) (s t : ι) (hst : s ≠ t) (x : ι → Bool)
    (hg : ∀ a' b' : Bool, g (Function.update (Function.update x s a') t b') =
      c₀ + ∑ p, ℓ p * bitR (Function.update (Function.update x s a') t b' p) +
        a * Net.relu (s₀ + ∑ p, v p * bitR (Function.update (Function.update x s a') t b' p))) :
    mixedDiff g s t x = a * Dq (s₀ + ∑ p, v p * bitR (Function.update (Function.update x s false) t false p)) (v s) (v t) := by
  unfold mixedDiff Dq
  rw [hg, hg, hg, hg]
  rw [lin_upd ℓ x s t hst true true, lin_upd ℓ x s t hst true false, lin_upd ℓ x s t hst false true,
    lin_upd v x s t hst true true, lin_upd v x s t hst true false, lin_upd v x s t hst false true]
  simp only [bitR, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
  ring_nf


theorem Wt_corner (r : ℕ) (B : Finset (Fin r × Fin 3)) (s t : Fin r × Fin 3) (hst : s ≠ t)
    (hs : s ∉ B) (ht : t ∉ B) (a b : Bool) :
    Wt r (Function.update (Function.update (fun p => decide (p ∈ B)) s a) t b) =
      ∑ p ∈ B, 2 ^ p.1.val + (if a then 2 ^ s.1.val else 0) + (if b then 2 ^ t.1.val else 0) := by
  have hts : t ∉ insert s B := by simp [Ne.symm hst, ht]
  cases a <;> cases b
  · have : Function.update (Function.update (fun p => decide (p ∈ B)) s false) t false =
        fun p => decide (p ∈ B) := by
      funext p; simp only [Function.update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp [*, Ne.symm hst]
    rw [this, Wt_ind]; simp
  · have : Function.update (Function.update (fun p => decide (p ∈ B)) s false) t true =
        fun p => decide (p ∈ insert t B) := by
      funext p; simp only [Function.update_apply, Finset.mem_insert]
      split_ifs with h1 h2 <;> subst_vars <;> simp [*, Ne.symm hst]
    rw [this, Wt_ind, Finset.sum_insert ht]; simp; ring
  · have : Function.update (Function.update (fun p => decide (p ∈ B)) s true) t false =
        fun p => decide (p ∈ insert s B) := by
      funext p; simp only [Function.update_apply, Finset.mem_insert]
      split_ifs with h1 h2 <;> subst_vars <;> simp [*, Ne.symm hst]
    rw [this, Wt_ind, Finset.sum_insert hs]; simp; ring
  · have : Function.update (Function.update (fun p => decide (p ∈ B)) s true) t true =
        fun p => decide (p ∈ insert t (insert s B)) := by
      funext p; simp only [Function.update_apply, Finset.mem_insert]
      split_ifs with h1 h2 <;> subst_vars <;> simp [*, Ne.symm hst]
    rw [this, Wt_ind, Finset.sum_insert hts, Finset.sum_insert hs]; simp; ring

theorem md_val (r : ℕ) (B : Finset (Fin r × Fin 3)) (s t : Fin r × Fin 3) (hst : s ≠ t)
    (hs : s ∉ B) (ht : t ∉ B) (hk : s.1 = t.1)
    (h1 : ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val < 2 ^ r - 1)
    (h2 : 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val + 2 * 2 ^ s.1.val) :
    mixedDiff (fun y => bitR (queryTarget r y)) s t (fun p => decide (p ∈ B)) = 1 := by
  unfold mixedDiff
  simp only [qt_eq, Wt_corner r B s t hst hs ht, ← hk]
  simp only [if_true, Bool.false_eq_true, if_false, add_zero]
  have e1 : 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val + 2 ^ s.1.val := by omega
  have e2 : ¬ 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val := by omega
  have e3 : ¬ 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val := by omega
  simp [bitR, e1, e2, e3]

theorem md_val2 (r : ℕ) (B : Finset (Fin r × Fin 3)) (s t u : Fin r × Fin 3) (hst : s ≠ t)
    (hs : s ∉ B) (ht : t ∉ B) (hus : u ≠ s) (hut : u ≠ t) (hu : u ∉ B) (hk : s.1 = t.1) (hk' : u.1 = s.1)
    (h1 : ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val < 2 ^ r - 1)
    (h2 : 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val + 2 * 2 ^ s.1.val) :
    mixedDiff (fun y => bitR (queryTarget r y)) s t (fun p => decide (p ∈ insert u B)) = -1 := by
  have hs' : s ∉ insert u B := by simp [Ne.symm hus, hs]
  have ht' : t ∉ insert u B := by simp [Ne.symm hut, ht]
  unfold mixedDiff
  simp only [qt_eq, Wt_corner r (insert u B) s t hst hs' ht', ← hk, Finset.sum_insert hu, hk']
  simp only [if_true, Bool.false_eq_true, if_false, add_zero]
  have e1 : 2 ^ r - 1 ≤ 2 ^ s.1.val + ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val + 2 ^ s.1.val := by omega
  have e2 : 2 ^ r - 1 ≤ 2 ^ s.1.val + ∑ p ∈ B, 2 ^ p.1.val + 2 ^ s.1.val := by omega
  have e3 : ¬ 2 ^ r - 1 ≤ 2 ^ s.1.val + ∑ p ∈ B, 2 ^ p.1.val := by omega
  simp [bitR, e1, e2, e3]

theorem finish (r : ℕ) (fix : Fin r × Fin 3 → Option Bool) (k : Fin r) (B : Finset (Fin r × Fin 3))
    (hfree : ∀ γ, fix (k, γ) = none) (hB : ∀ γ, (k, γ) ∉ B)
    (hcompat : ∀ p bit, fix p = some bit → decide (p ∈ B) = bit)
    (h1 : ∑ p ∈ B, 2 ^ p.1.val + 2 ^ k.val < 2 ^ r - 1)
    (h2 : 2 ^ r - 1 ≤ ∑ p ∈ B, 2 ^ p.1.val + 2 * 2 ^ k.val) :
    ¬ ∃ (c₀ a s : ℝ) (ℓ v : Fin r × Fin 3 → ℝ), ∀ y : Fin r × Fin 3 → Bool,
        (∀ p bit, fix p = some bit → y p = bit) →
          bitR (queryTarget r y) =
            c₀ + ∑ p, ℓ p * bitR (y p) + a * Net.relu (s + ∑ p, v p * bitR (y p)) := by
  rintro ⟨c₀, a, s₀, ℓ, v, hrep⟩
  have hst : ((k, 0) : Fin r × Fin 3) ≠ (k, 1) := by simp
  have hsu : ((k, 2) : Fin r × Fin 3) ≠ (k, 0) := by simp
  have htu : ((k, 2) : Fin r × Fin 3) ≠ (k, 1) := by simp
  have corner : ∀ (C : Finset (Fin r × Fin 3)), (∀ p bit, fix p = some bit → decide (p ∈ C) = bit) →
      ∀ a' b' : Bool, (fun y => bitR (queryTarget r y))
        (Function.update (Function.update (fun p => decide (p ∈ C)) (k, 0) a') (k, 1) b') = _ :=
    fun C hC a' b' => hrep _ (by
      intro p bit hp
      simp only [Function.update_apply]
      split_ifs with q1 q2
      · subst q1; rw [hfree] at hp; cases hp
      · subst q2; rw [hfree] at hp; cases hp
      · exact hC p bit hp)
  have m1 := md_rep (fun y => bitR (queryTarget r y)) c₀ a s₀ ℓ v _ _ hst (fun p => decide (p ∈ B)) (corner B hcompat)
  have hcompat2 : ∀ p bit, fix p = some bit → decide (p ∈ insert (k, 2) B) = bit := by
    intro p bit hp
    have : p ≠ (k, 2) := by rintro rfl; rw [hfree] at hp; cases hp
    simpa [this] using hcompat p bit hp
  have m2 := md_rep (fun y => bitR (queryTarget r y)) c₀ a s₀ ℓ v _ _ hst (fun p => decide (p ∈ insert (k, 2) B)) (corner _ hcompat2)
  rw [md_val r B _ _ hst (hB 0) (hB 1) rfl h1 h2] at m1
  rw [md_val2 r B _ _ _ hst (hB 0) (hB 1) hsu htu (hB 2) rfl rfl h1 h2] at m2
  exact Dq_absurd _ _ _ _ _ m1 m2


theorem part7 (r : ℕ) (hr : 6 ≤ r) (fix : Fin r × Fin 3 → Option Bool)
    (hfix : ((∀ p, fix p ≠ some true) ∧ (Finset.univ.filter (fun p => fix p ≠ none)).card ≤ 2) ∨
        (∃ p₀, fix p₀ = some true ∧ ∀ p, p ≠ p₀ → fix p = none)) :
    ¬ ∃ (c₀ a s : ℝ) (ℓ v : Fin r × Fin 3 → ℝ), ∀ y : Fin r × Fin 3 → Bool,
        (∀ p bit, fix p = some bit → y p = bit) →
          bitR (queryTarget r y) =
            c₀ + ∑ p, ℓ p * bitR (y p) + a * Net.relu (s + ∑ p, v p * bitR (y p)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have hm : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  have p2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have p1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  let L2 : Fin (m + 3) := ⟨m + 2, by omega⟩
  let L1 : Fin (m + 3) := ⟨m + 1, by omega⟩
  let L0 : Fin (m + 3) := ⟨m, by omega⟩
  rcases hfix with ⟨hno, hcard⟩ | ⟨p₀, hp₀, hoth⟩
  · set Z := Finset.univ.filter (fun p => fix p ≠ none) with hZ
    have three : ∀ a b c : Fin (m + 3) × Fin 3, a ≠ b → a ≠ c → b ≠ c →
        fix a ≠ none → fix b ≠ none → fix c ≠ none → False := by
      intro a b c hab hac hbc ha hb hc
      have hsub : ({a, b, c} : Finset _) ⊆ Z := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> simpa [hZ]
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
      omega
    have compat : ∀ B : Finset (Fin (m + 3) × Fin 3), (∀ p ∈ B, fix p = none) →
        ∀ p bit, fix p = some bit → decide (p ∈ B) = bit := by
      intro B hB p bit hp
      have hpB : p ∉ B := fun h => by rw [hB p h] at hp; cases hp
      cases bit
      · simp [hpB]
      · exact absurd hp (hno p)
    by_cases hA : ∀ γ, fix (L2, γ) = none
    · apply finish _ fix L2 ∅ hA (by simp) (compat ∅ (by simp))
      · simp [L2]; omega
      · simp [L2]; omega
    push Not at hA
    obtain ⟨γ2, hγ2⟩ := hA
    obtain ⟨γa, hγa⟩ : ∃ γ, fix (L2, γ) = none := by
      by_contra hcon; push Not at hcon
      exact three (L2, 0) (L2, 1) (L2, 2) (by simp) (by simp) (by simp) (hcon 0) (hcon 1) (hcon 2)
    by_cases hB1 : ∀ γ, fix (L1, γ) = none
    · apply finish _ fix L1 {(L2, γa)} hB1 (by simp [L1, L2]) (compat _ (by simp [hγa]))
      · simp [L1, L2]; omega
      · simp [L1, L2]; omega
    push Not at hB1
    obtain ⟨γ1, hγ1⟩ := hB1
    obtain ⟨γb, hγb⟩ : ∃ γ, fix (L1, γ) = none := by
      by_contra hcon; push Not at hcon
      exact three (L1, 0) (L1, 1) (L1, 2) (by simp) (by simp) (by simp) (hcon 0) (hcon 1) (hcon 2)
    have h0 : ∀ γ, fix (L0, γ) = none := by
      intro γ; by_contra hcon
      exact three (L2, γ2) (L1, γ1) (L0, γ) (by simp [L2, L1]) (by simp [L2, L0]) (by simp [L1, L0])
        hγ2 hγ1 hcon
    have hne : ((L2, γa) : Fin (m + 3) × Fin 3) ≠ (L1, γb) := by simp [L2, L1]
    apply finish _ fix L0 {(L2, γa), (L1, γb)} h0 (by simp [L0, L1, L2])
      (compat _ (by simp [hγa, hγb]))
    · rw [Finset.sum_pair hne]; simp [L0, L1, L2]; omega
    · rw [Finset.sum_pair hne]; simp [L0, L1, L2]; omega
  · have compat : ∀ p bit, fix p = some bit → decide (p ∈ ({p₀} : Finset _)) = bit := by
      intro p bit hp
      by_cases h : p = p₀
      · subst h; rw [hp₀] at hp; cases hp; simp
      · rw [hoth p h] at hp; cases hp
    by_cases hlev : p₀.1 = L2
    · have hfree : ∀ γ, fix (L1, γ) = none := by
        intro γ; apply hoth; intro h; rw [← h] at hlev; simp [L1, L2] at hlev
      apply finish _ fix L1 {p₀} hfree
        (by intro γ h; simp at h; rw [← h] at hlev; simp [L1, L2] at hlev) compat
      · rw [Finset.sum_singleton, hlev]; simp [L1, L2]; omega
      · rw [Finset.sum_singleton, hlev]; simp [L1, L2]; omega
    · have hfree : ∀ γ, fix (L2, γ) = none := by
        intro γ; apply hoth; intro h; rw [← h] at hlev; exact hlev rfl
      have hle : p₀.1.val ≤ m + 1 := by
        have := p₀.1.isLt
        have : p₀.1.val ≠ m + 2 := fun h => hlev (Fin.ext h)
        omega
      have hpow : 2 ^ p₀.1.val ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hle
      apply finish _ fix L2 {p₀} hfree
        (by intro γ h; simp at h; rw [← h] at hlev; exact hlev rfl) compat
      · rw [Finset.sum_singleton]; show 2 ^ p₀.1.val + 2 ^ (m + 2) < 2 ^ (m + 3) - 1; omega
      · rw [Finset.sum_singleton]; show 2 ^ (m + 3) - 1 ≤ 2 ^ p₀.1.val + 2 * 2 ^ (m + 2)
        rw [p3, p2]
        generalize 2 ^ p₀.1.val = D at *
        omega

end L47

namespace L47b

variable {c : CalibData}

def IsQB (o : Occ c) : Prop := ∃ (b' : Fin c.J) (i' : Fin c.r) (γ' : Fin 3) (k : Fin 2), o = .base (.query b' i' γ') k

abbrev CodeT (c : CalibData) := ((Fin c.n ⊕ Fin c.na ⊕ Unit) × Fin 2) ⊕ (Fin c.p ⊕ Fin 2 ⊕ Fin 4)

def code : Occ c → CodeT c
  | .base (.source j) k => .inl (.inl j, k)
  | .base (.anchor h) k => .inl (.inr (.inl h), k)
  | .base .control k => .inl (.inr (.inr ()), k)
  | .base (.query _ _ _) k => .inl (.inr (.inr ()), k)
  | .sel k => .inr (.inl k)
  | .gam k => .inr (.inr (.inl k))
  | .gainPos => .inr (.inr (.inr 0))
  | .gainNeg => .inr (.inr (.inr 1))
  | .biasHi => .inr (.inr (.inr 2))
  | .biasLo => .inr (.inr (.inr 3))

theorem code_inj (o o' : Occ c) (h : ¬ IsQB o) (h' : ¬ IsQB o') (e : code o = code o') : o = o' := by
  rcases o with ⟨t, k⟩ | k | k | _ | _ | _ | _ <;>
  rcases o' with ⟨t', k'⟩ | k' | k' | _ | _ | _ | _ <;>
  (try cases t) <;> (try cases t') <;> simp_all [code, IsQB]

theorem card_code : Nat.card (CodeT c) = c.K := by
  unfold CodeT
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_unit, CalibData.K, CalibData.na]
  ring

theorem part1 (N : Net (Coord c) (Occ c)) (hN : N.Permitted InventoryRule.atMostOnce 4) :
    ∃ b : Fin c.J, ∀ (i : Fin c.r) (γ : Fin 3) (v : Fin (N.h + 1)) (o : Occ c),
        N.occ (.inEdge (.query b i γ) v) = some o →
          ∃ (b' : Fin c.J) (i' : Fin c.r) (γ' : Fin 3) (k : Fin 2),
            o = .base (.query b' i' γ') k ∧ c.inv o = (c.F : ℚ) * 2 ^ i'.val + 2 * c.w := by
  by_contra hcon
  push Not at hcon
  have key : ∀ b : Fin c.J, ∃ (i : Fin c.r) (γ : Fin 3) (v : Fin (N.h + 1)) (o : Occ c),
      N.occ (.inEdge (.query b i γ) v) = some o ∧ ¬ IsQB o := by
    intro b
    obtain ⟨i, γ, v, o, ho, hno⟩ := hcon b
    refine ⟨i, γ, v, o, ho, ?_⟩
    rintro ⟨b', i', γ', k, rfl⟩
    exact hno b' i' γ' k rfl rfl
  choose i γ v o ho hnq using key
  have hinj : Function.Injective (fun b => code (o b)) := by
    intro b₁ b₂ e
    have := code_inj _ _ (hnq b₁) (hnq b₂) e
    have hp := hN.2.2.2.1 _ _ (o b₁) (ho b₁) (by rw [this]; exact ho b₂)
    simp only [Pos.inEdge.injEq, Coord.query.injEq] at hp
    exact hp.1.1
  have := Nat.card_le_card_of_injective _ hinj
  rw [card_code, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  simp only [CalibData.J] at this
  omega

end L47b

namespace L47c

theorem part2 (c : CalibData) (hc : c.Valid) (b : Fin c.J) (y : Fin c.r × Fin 3 → Bool) :
    c.target (c.blockEmbed b y) = queryTarget c.r y := by
  obtain ⟨hqp, hq5, hβ, hTq, hpn, hrp, hqr, hQ, hFe, hF1, hF2, hMe, hM1, hM2⟩ := hc
  have hM : 1 ≤ c.M := by nlinarith
  have hw0 : 0 < c.w := by unfold CalibData.w; positivity
  have hw1 : c.w ≤ 1 := by
    unfold CalibData.w
    rw [div_le_one (by exact_mod_cast (by omega : 0 < c.M))]; exact_mod_cast hM
  have hd : 3 * c.r ≤ c.d := by
    unfold CalibData.d CalibData.R CalibData.J; nlinarith
  have hF : (6 * c.r + 1 : ℚ) < c.F := by exact_mod_cast (by omega : 6 * c.r + 1 < c.F)
  let φ : Fin c.r × Fin 3 → Coord c := fun p => .query b p.1 p.2
  have hφ : Function.Injective φ := by
    intro p q h; simp only [φ, Coord.query.injEq] at h; exact Prod.ext h.2.1 h.2.2
  have hs : c.score (c.blockEmbed b y) =
      ∑ p : Fin c.r × Fin 3, ((c.F : ℚ) * 2 ^ p.1.val + 2 * c.w) * (if y p then 1 else 0) := by
    unfold CalibData.score
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)), Finset.sum_image (fun p _ q _ h => hφ h)]
    · apply Finset.sum_congr rfl; intro p _; simp [φ, CalibData.blockEmbed, CalibData.baseline]
    · intro t _ ht
      cases t with
      | query b' i γ =>
        have : b' ≠ b := by
          rintro rfl; exact ht (Finset.mem_image.mpr ⟨(i, γ), Finset.mem_univ _, rfl⟩)
        simp [CalibData.blockEmbed, this]
      | _ => simp [CalibData.blockEmbed]
  set N : ℚ := ∑ p : Fin c.r × Fin 3, (if y p then (1:ℚ) else 0) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)
  have hN1 : N ≤ 3 * c.r := by
    calc N ≤ ∑ p : Fin c.r × Fin 3, (1:ℚ) := Finset.sum_le_sum (fun p _ => by split_ifs <;> norm_num)
      _ = 3 * c.r := by simp; ring
  set Wq : ℕ := ∑ p : Fin c.r × Fin 3, 2 ^ p.1.val * (if y p then 1 else 0) with hWq
  have hs2 : c.score (c.blockEmbed b y) = (c.F : ℚ) * (Wq : ℚ) + 2 * c.w * N := by
    rw [hs, hWq, hN]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
  have hP : (c.P : ℚ) = c.F * ((2 ^ c.r - 1 : ℕ) : ℚ) := by
    unfold CalibData.P CalibData.Q; push_cast; ring
  unfold CalibData.target queryTarget
  rw [hs2, hP]
  have hF0 : (0 : ℚ) ≤ c.F := by positivity
  by_cases h : 2 ^ c.r - 1 ≤ Wq
  · have : ((2 ^ c.r - 1 : ℕ) : ℚ) ≤ Wq := by exact_mod_cast h
    rw [← hWq] at *
    simp only [h, decide_true, decide_eq_true_eq]
    nlinarith
  · have : (Wq : ℚ) + 1 ≤ ((2 ^ c.r - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : Wq + 1 ≤ 2 ^ c.r - 1)
    rw [← hWq] at *
    simp only [h, decide_false, decide_eq_false_iff_not, not_le]
    nlinarith

end L47c

theorem solution (c : CalibData) (hc : c.Valid) :
    (∀ N : Net (Coord c) (Occ c), N.Permitted InventoryRule.atMostOnce 4 →
      ∃ b : Fin c.J, ∀ (i : Fin c.r) (γ : Fin 3) (v : Fin (N.h + 1)) (o : Occ c),
        N.occ (.inEdge (.query b i γ) v) = some o →
          ∃ (b' : Fin c.J) (i' : Fin c.r) (γ' : Fin 3) (k : Fin 2),
            o = .base (.query b' i' γ') k ∧ c.inv o = (c.F : ℚ) * 2 ^ i'.val + 2 * c.w) ∧
    (∀ (b : Fin c.J) (y : Fin c.r × Fin 3 → Bool),
      c.target (c.blockEmbed b y) = queryTarget c.r y) ∧
    queryTarget c.r (fun _ => false) = false ∧
    (∀ p : Fin c.r × Fin 3, queryTarget c.r (fun p' => decide (p' = p)) = false) ∧
    (∀ S : Finset (Fin c.r × Fin 3), S.card ≤ 2 →
      queryTarget c.r (fun p => decide (p ∉ S)) = true) ∧
    (∀ p : Fin c.r × Fin 3, ∃ y : Fin c.r × Fin 3 → Bool,
      queryTarget c.r (Function.update y p false) ≠ queryTarget c.r (Function.update y p true)) ∧
    (∀ fix : Fin c.r × Fin 3 → Option Bool,
      (((∀ p, fix p ≠ some true) ∧ (Finset.univ.filter (fun p => fix p ≠ none)).card ≤ 2) ∨
        (∃ p₀, fix p₀ = some true ∧ ∀ p, p ≠ p₀ → fix p = none)) →
      ¬ ∃ (c₀ a s : ℝ) (ℓ v : Fin c.r × Fin 3 → ℝ), ∀ y : Fin c.r × Fin 3 → Bool,
        (∀ p bit, fix p = some bit → y p = bit) →
          bitR (queryTarget c.r y) =
            c₀ + ∑ p, ℓ p * bitR (y p) + a * Net.relu (s + ∑ p, v p * bitR (y p))) := by
  have hr : 6 ≤ c.r := by
    obtain ⟨-, hq5, -, -, -, -, hqr, -⟩ := hc; omega
  exact ⟨fun N hN => L47b.part1 N hN, fun b y => L47c.part2 c hc b y, L47.part3 _ (by omega),
    L47.part4 _ (by omega), fun S hS => L47.part5 _ (by omega) S hS, L47.part6 _,
    fun fix hfix => L47.part7 _ hr fix hfix⟩
