-- Prove2me | solution 1 for ChalmersZiegler2026.parameter_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:54:34.714069+00:00
-- url     : https://prove2.me/submissions/944f24c9-3c10-4b20-b268-b9888de52371

import Mathlib
import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
set_option autoImplicit false

set_option autoImplicit false

namespace ChalmersZiegler2026

theorem intro_example : ∀ p p' : Fin 15, p ≠ p' →
    ∑ q, |introPoint p q - introPoint p' q| = 14 := by
  decide +kernel

theorem intro_final_coordinate :
    (∑ p : Fin 15, ∑ p' : Fin 15,
      if p < p' then |introPoint p 50 - introPoint p' 50| else 0) = 16 * 14 := by
  decide +kernel

theorem sign_combination (a b c d : ℝ) (ha : IsSign a) (hb : IsSign b) (hc : IsSign c)
    (hd : IsSign d) (h : a * b = c * d) :
    IsSign ((a - b + (c + d)) / 2) ∧ IsSign ((a - b - (c + d)) / 2) := by
  unfold IsSign at *
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> (try norm_num at h) <;> norm_num

theorem correction_identity (σ a b c d a' b' c' d' : ℝ) (hσ : 0 ≤ σ)
    (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d) (h : a * b = c * d)
    (ha' : IsSign a') (hb' : IsSign b') (hc' : IsSign c') (hd' : IsSign d')
    (h' : a' * b' = c' * d') :
    |4 * σ * ((a - b + (c + d)) / 2) - 4 * σ * ((a' - b' + (c' + d')) / 2)|
      + |4 * σ * ((a - b - (c + d)) / 2) - 4 * σ * ((a' - b' - (c' + d')) / 2)|
      = σ * (((a - a') - (b - b')) ^ 2 + ((c - c') + (d - d')) ^ 2) := by
  obtain ⟨h1, h2⟩ := sign_combination a b c d ha hb hc hd h
  obtain ⟨h1', h2'⟩ := sign_combination a' b' c' d' ha' hb' hc' hd' h'
  have key : ∀ s t : ℝ, IsSign s → IsSign t → |4 * σ * s - 4 * σ * t| = 2 * σ * (s - t) ^ 2 := by
    intro s t hs ht
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 4 * σ)]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num <;> ring
  rw [key _ _ h1 h1', key _ _ h2 h2']
  ring

theorem psi_kernel {D E : Type*} [Field D] [CharP D 2] [AddCommGroup E] (J : D →+ E)
    (hJ : Function.Injective J) (v w : D) : psiMap J v w = 0 ↔ w = 0 ∨ w = v := by
  unfold psiMap
  have h2 : (2 : D) = 0 := CharP.cast_eq_zero D 2
  rw [show (0 : E) = J 0 from (map_zero J).symm, hJ.eq_iff]
  constructor
  · intro h
    have : w * (w + v) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact Or.inl h0
    · right
      have : w = -v := eq_neg_of_add_eq_zero_left h0
      rw [this, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  · rintro (rfl | rfl)
    · ring
    · rw [show w ^ 2 + w * w = 2 * (w * w) by ring, h2, zero_mul]

theorem psi_additive {D E : Type*} [Field D] [CharP D 2] [AddCommGroup E] (J : D →+ E)
    (v w₁ w₂ : D) : psiMap J v (w₁ + w₂) = psiMap J v w₁ + psiMap J v w₂ := by
  unfold psiMap
  have h2 : (2 : D) = 0 := CharP.cast_eq_zero D 2
  rw [← map_add]
  congr 1
  have : (w₁ + w₂) ^ 2 = w₁ ^ 2 + w₂ ^ 2 + 2 * (w₁ * w₂) := by ring
  rw [this, h2]
  ring

theorem count_from_ratio (r : ℕ) (hr : 1 ≤ r) (d n N S R C d₀ : ℝ) (hn : 0 < n)
    (hS : 0 < S) (hN : 4 * r ≤ N) (hSb : 4 * r * C * d₀ ≤ S)
    (hR : 4 * r * S ≤ R) (h : d / n ≤ C * d₀ / S + 1 / N + S / R) : r * d < n := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (0 : ℝ) < 4 * r := by linarith
  have hNp : 0 < N := by linarith
  have hRp : 0 < R := by nlinarith
  have t1 : C * d₀ / S ≤ 1 / (4 * r) := by
    rw [div_le_div_iff₀ hS h4]; nlinarith
  have t2 : 1 / N ≤ 1 / (4 * r) := one_div_le_one_div_of_le h4 hN
  have t3 : S / R ≤ 1 / (4 * r) := by
    rw [div_le_div_iff₀ hRp h4]; nlinarith
  have hsum : d / n ≤ 3 / (4 * r) := by
    have : C * d₀ / S + 1 / N + S / R ≤ 3 / (4 * r) := by
      have : (3 : ℝ) / (4 * r) = 1 / (4 * r) + 1 / (4 * r) + 1 / (4 * r) := by ring
      linarith
    linarith
  rw [div_le_div_iff₀ hn h4] at hsum
  nlinarith

theorem kusner_false_of_main
    (h : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
      A.card = r * d + 1 ∧ IsL1Equilateral A) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ), IsL1Equilateral A ∧ 2 * d < A.card := by
  obtain ⟨d, hd, A, hc, hA⟩ := h 2
  exact ⟨d, hd, A, hA, by omega⟩

theorem signedBasis_spec (d : ℕ) :
    (signedBasis d).card = 2 * d ∧ IsL1Equilateral (signedBasis d) := by
  unfold signedBasis
  set f : Fin d × Bool → (Fin d → ℝ) := fun p j =>
    if j = p.1 then (if p.2 then (1 / 2 : ℝ) else -(1 / 2)) else 0 with hf
  have hinj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ h
    have h1 := congrFun h i
    simp only [hf] at h1
    by_cases hii : i = i'
    · subst hii
      cases s <;> cases s' <;> first | rfl | (norm_num at h1)
    · simp only [if_true] at h1
      rw [if_neg (fun h => hii h)] at h1
      cases s <;> norm_num at h1
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp [Finset.card_univ, mul_comm]
  · intro x hx y hy hxy
    obtain ⟨⟨i, s⟩, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨i', s'⟩, -, rfl⟩ := Finset.mem_image.mp hy
    unfold l1dist
    by_cases hii : i = i'
    · subst hii
      have hs : s ≠ s' := by rintro rfl; exact hxy rfl
      have key : ∀ j, |f (i, s) j - f (i, s') j| = if j = i then 1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [hf, if_true]
          cases s <;> cases s' <;> simp at hs ⊢ <;> norm_num
        · simp [hf, hj]
      simp only [key, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · have key : ∀ j, |f (i, s) j - f (i', s') j|
          = (if j = i then 1 / 2 else 0) + (if j = i' then 1 / 2 else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [hf, if_true, if_neg hii]
          cases s <;> norm_num
        · by_cases hj' : j = i'
          · subst hj'
            simp only [hf, if_true, if_neg hj]
            cases s' <;> norm_num
          · simp [hf, hj, hj']
      simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num

theorem intro_example_real :
    (Finset.univ.image (fun p : Fin 15 => fun q : Fin 51 => (introPoint p q : ℝ) / 14)).card = 15 ∧
      IsL1Equilateral (Finset.univ.image
        (fun p : Fin 15 => fun q : Fin 51 => (introPoint p q : ℝ) / 14)) := by
  set g : Fin 15 → (Fin 51 → ℝ) := fun p q => (introPoint p q : ℝ) / 14 with hg
  have hdist : ∀ p p' : Fin 15, p ≠ p' → l1dist (g p) (g p') = 1 := by
    intro p p' hpp
    unfold l1dist
    have : ∀ q, |g p q - g p' q| = ((|introPoint p q - introPoint p' q| : ℤ) : ℝ) / 14 := by
      intro q
      simp only [hg]
      rw [← sub_div, abs_div, Int.cast_abs, Int.cast_sub]
      norm_num
    rw [Finset.sum_congr rfl (fun q _ => this q), ← Finset.sum_div, ← Int.cast_sum,
      intro_example p p' hpp]
    norm_num
  have hinj : Function.Injective g := by
    intro p p' h
    by_contra hpp
    have := hdist p p' hpp
    rw [h] at this
    simp [l1dist] at this
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro x hx y hy hxy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hy
    exact hdist p p' (fun h => hxy (h ▸ rfl))

theorem coordinate_average {d : ℕ} (A : Finset (Fin d → ℝ)) (hA : IsL1Equilateral A) :
    ∑ j, ∑ p ∈ A.offDiag, |p.1 j - p.2 j| = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
  rw [Finset.sum_comm]
  have : ∀ p ∈ A.offDiag, ∑ j, |p.1 j - p.2 j| = 1 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact hA p.1 hp.1 p.2 hp.2.1 hp.2.2
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul, mul_one,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

theorem coordinate_bound_implies_two_d {d : ℕ} (A : Finset (Fin d → ℝ))
    (hA : IsL1Equilateral A) (h2 : 2 ≤ A.card)
    (hcoord : ∀ j, ∑ p ∈ A.offDiag, |p.1 j - p.2 j| ≤ 2 * ((A.card : ℝ) - 1)) :
    A.card ≤ 2 * d := by
  have havg := coordinate_average A hA
  have hle : ∑ j, ∑ p ∈ A.offDiag, |p.1 j - p.2 j| ≤ ∑ _j : Fin d, 2 * ((A.card : ℝ) - 1) :=
    Finset.sum_le_sum (fun j _ => hcoord j)
  rw [havg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have h2' : (2 : ℝ) ≤ A.card := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (A.card : ℝ) - 1 := by linarith
  have : (A.card : ℝ) ≤ 2 * d := by nlinarith
  exact_mod_cast this

theorem cut_identity {α : Type*} {k : ℕ} (S : Fin k → Set α) (hS : Monotone S)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (x y : α) :
    |∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) x
        - ∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) y|
      = ∑ i, w i * ((S i).indicator (fun _ => (1 : ℝ)) x
        - (S i).indicator (fun _ => (1 : ℝ)) y) ^ 2 := by
  set δ : Fin k → ℝ := fun i => (S i).indicator (fun _ => (1 : ℝ)) x
    - (S i).indicator (fun _ => (1 : ℝ)) y with hδ
  have hsq : ∀ i, δ i ^ 2 = |δ i| := by
    intro i
    simp only [hδ]
    by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;> simp [hx, hy]
  have hsplit : (∀ i, 0 ≤ δ i) ∨ (∀ i, δ i ≤ 0) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
    have hi' : x ∉ S i ∧ y ∈ S i := by
      constructor
      · intro hx
        by_cases hy : y ∈ S i <;> norm_num [hδ, hx, hy] at hi
      · by_contra hy
        by_cases hx : x ∈ S i <;> norm_num [hδ, hx, hy] at hi
    have hj' : x ∈ S j ∧ y ∉ S j := by
      constructor
      · by_contra hx
        by_cases hy : y ∈ S j <;> norm_num [hδ, hx, hy] at hj
      · intro hy
        by_cases hx : x ∈ S j <;> norm_num [hδ, hx, hy] at hj
    rcases le_total i j with hij | hij
    · exact hj'.2 (hS hij hi'.2)
    · exact hi'.1 (hS hij hj'.1)
  have hlhs : ∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) x
        - ∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) y = ∑ i, w i * δ i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hδ]; ring
  rw [hlhs]
  change |∑ i, w i * δ i| = ∑ i, w i * δ i ^ 2
  simp only [hsq]
  rcases hsplit with h | h
  · rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (h i)))]
    exact Finset.sum_congr rfl (fun i _ => by rw [abs_of_nonneg (h i)])
  · rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (h i))),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [abs_of_nonpos (h i)]; ring)

theorem char_sum {n : ℕ} (x y : Fin n → ZMod 2) (hxy : x ≠ y) :
    ∑ b : Fin n → ZMod 2, (binChar b x - binChar b y) ^ 2 = 2 * 2 ^ n := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  set e : Fin n → ZMod 2 := Pi.single i 1 with he
  set h : (Fin n → ZMod 2) → ℝ := fun b => (binChar b x - binChar b y) ^ 2 with hh
  have hsq : ∀ p q : ZMod 2, ((if p = 0 then (1 : ℝ) else -1) - (if q = 0 then 1 else -1)) ^ 2
      = if p = q then 0 else 4 := by
    have h01 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    intro p q
    rcases h01 p with rfl | rfl <;> rcases h01 q with rfl | rfl <;>
      simp only [h10, h10.symm, if_true, if_false] <;> norm_num
  have hpair : ∀ b, h b + h (b + e) = 4 := by
    intro b
    simp only [hh, binChar, add_dotProduct, he, single_dotProduct, one_mul, hsq]
    generalize b ⬝ᵥ x = p
    generalize b ⬝ᵥ y = q
    revert hi
    generalize x i = xi
    generalize y i = yi
    intro hi
    have c1 : ¬ (p = q ∧ p + xi = q + yi) := by revert p q xi yi; decide
    have c2 : ¬ (p ≠ q ∧ p + xi ≠ q + yi) := by revert p q xi yi; decide
    split_ifs with h1 h2 h2
    · exact absurd ⟨h1, h2⟩ c1
    · norm_num
    · norm_num
    · exact absurd ⟨h1, h2⟩ c2
  have hshift : ∑ b, h (b + e) = ∑ b, h b := Equiv.sum_comp (Equiv.addRight e) h
  have htot : ∑ b, (h b + h (b + e)) = ∑ _b : Fin n → ZMod 2, (4 : ℝ) :=
    Finset.sum_congr rfl (fun b _ => hpair b)
  rw [Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_univ] at htot
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at htot
  change ∑ b, h b = _
  push_cast at htot
  linarith

theorem parameter_bounds_arch (k : ℕ) :
    (∀ i < k, k * (2 ^ (2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i))) ^ 2
        ≤ 2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1)))) ∧
    2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1))) < 2 ^ (80 * ((2 * k + 2) * (k + 1))) ∧
    2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2 ∧ 2 * k ^ 2 + k ≤ 2 ^ (2 * k + 2) ∧
    (∀ i < k,
      16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i ≤ 18 * ((2 * k + 2) * (k + 1)) ∧
      2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)
        ≤ 2 * (80 * ((2 * k + 2) * (k + 1))) ∧
      2 * (80 * ((2 * k + 2) * (k + 1))) + (2 * k + 2)
        ≤ 13 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)) := by
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hj : 2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2 := by
    rw [show 2 * k + 2 = k * 2 + 2 by ring, pow_add, pow_mul]; ring
  have hji : ∀ i < k, (2 * k + 2) * i ≤ (2 * k + 2) * (k + 1) :=
    fun i hi => Nat.mul_le_mul_left _ (by omega)
  have hjL : 2 * k + 2 ≤ (2 * k + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, hj, ?_, ?_⟩
  · intro i hi
    rw [← pow_mul]
    have hkj : k ≤ 2 ^ (2 * k + 2) := by
      have : 2 ^ k ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc k * 2 ^ (2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i) * 2)
        ≤ 2 ^ (2 * k + 2) * 2 ^ (2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i) * 2) :=
          Nat.mul_le_mul_right _ hkj
      _ = 2 ^ ((2 * k + 2) + 2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i) * 2) := by
          rw [← pow_add]
      _ ≤ 2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1))) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have := hji i hi
          have e2 : 2 * (2 * k + 2) * i = 2 * ((2 * k + 2) * i) := by ring
          omega
  · apply Nat.pow_lt_pow_right (by norm_num)
    omega
  · rw [hj]
    have h1 : k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk2.le 2
    have h2 : k ≤ k ^ 2 := by nlinarith
    omega
  · intro i hi
    have := hji i hi
    have e2 : 2 * (2 * k + 2) * i = 2 * ((2 * k + 2) * i) := by ring
    omega

theorem equalisation_dimension (N R S C d₀ : ℕ) (hN : 1 ≤ N) (hS : 0 < S) (hR : S ≤ R) :
    ((N : ℝ) * (R / S : ℕ) * C * (R : ℝ) ^ (N - 1) * d₀ + (N : ℝ) * (R : ℝ) ^ N
        - ((N : ℝ) - 1) * (R / S : ℕ) * S * (R : ℝ) ^ (N - 1)) / ((N : ℝ) * (R : ℝ) ^ N)
      = ((R / S : ℕ) * S / R : ℝ) * (C * d₀ / S) + 1 / N
        + (1 - 1 / (N : ℝ)) * (((R : ℝ) - (R / S : ℕ) * S) / R) ∧
    ((N : ℝ) * (R / S : ℕ) * C * (R : ℝ) ^ (N - 1) * d₀ + (N : ℝ) * (R : ℝ) ^ N
        - ((N : ℝ) - 1) * (R / S : ℕ) * S * (R : ℝ) ^ (N - 1)) / ((N : ℝ) * (R : ℝ) ^ N)
      ≤ C * d₀ / S + 1 / N + S / R := by
  have hPS : ((R / S : ℕ) : ℝ) * S ≤ R := by exact_mod_cast Nat.div_mul_le_self R S
  have hPS' : (R : ℝ) < ((R / S : ℕ) : ℝ) * S + S := by exact_mod_cast Nat.lt_div_mul_add hS
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hRr : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le hS hR)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have heq : ((N : ℝ) * (R / S : ℕ) * C * (R : ℝ) ^ (N - 1) * d₀ + (N : ℝ) * (R : ℝ) ^ N
        - ((N : ℝ) - 1) * (R / S : ℕ) * S * (R : ℝ) ^ (N - 1)) / ((N : ℝ) * (R : ℝ) ^ N)
      = ((R / S : ℕ) * S / R : ℝ) * (C * d₀ / S) + 1 / N
        + (1 - 1 / (N : ℝ)) * (((R : ℝ) - (R / S : ℕ) * S) / R) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    have hRM : (0 : ℝ) < (R : ℝ) ^ M := pow_pos hRr M
    field_simp
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hC : (0 : ℝ) ≤ C * d₀ / S := by positivity
  have t1 : ((R / S : ℕ) * S / R : ℝ) * (C * d₀ / S) ≤ C * d₀ / S := by
    have : ((R / S : ℕ) * S / R : ℝ) ≤ 1 := by rw [div_le_one hRr]; exact hPS
    nlinarith
  have t3 : (1 - 1 / (N : ℝ)) * (((R : ℝ) - (R / S : ℕ) * S) / R) ≤ S / R := by
    have h0 : (0 : ℝ) ≤ ((R : ℝ) - (R / S : ℕ) * S) / R := div_nonneg (by linarith) hRr.le
    have h1 : 1 - 1 / (N : ℝ) ≤ 1 := by have : 0 < 1 / (N : ℝ) := by positivity
                                        linarith
    have h2 : 0 ≤ 1 - 1 / (N : ℝ) := by rw [sub_nonneg, div_le_one hNp]; exact hNr
    have h3 : ((R : ℝ) - (R / S : ℕ) * S) / R ≤ S / R :=
      div_le_div_of_nonneg_right (by linarith) hRr.le
    nlinarith
  linarith

theorem torus_transfer {d : ℕ} (A : Finset (Fin d → ℝ)) (hA : IsL1Equilateral A) :
    ∃ B : Finset (Fin d → UnitAddCircle), B.card = A.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → torusDist x y = 1 / 3 := by
  classical
  set φ : (Fin d → ℝ) → (Fin d → UnitAddCircle) :=
    fun x j => ((x j / 3 : ℝ) : UnitAddCircle) with hφ
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → torusDist (φ x) (φ y) = 1 / 3 := by
    intro x hx y hy hxy
    have h1 := hA x hx y hy hxy
    unfold l1dist at h1
    unfold torusDist
    have hterm : ∀ j, ‖φ x j - φ y j‖ = |x j - y j| / 3 := by
      intro j
      have hle : |x j - y j| ≤ 1 := by
        rw [← h1]
        exact Finset.single_le_sum (f := fun j => |x j - y j|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ j)
      simp only [hφ]
      rw [← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr]
      · rw [← sub_div, abs_div]; norm_num
      · rw [← sub_div, abs_div]; norm_num; linarith
    simp only [hterm, ← Finset.sum_div, h1]
  have hinj : Set.InjOn φ A := by
    intro x hx y hy h
    by_contra hxy
    have := hdist x hx y hy hxy
    rw [h] at this
    simp [torusDist] at this
  refine ⟨A.image φ, Finset.card_image_of_injOn hinj, ?_⟩
  intro x' hx' y' hy' hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  exact hdist x hx y hy (fun h => hne (h ▸ rfl))

theorem torus_unbounded_of_main
    (h : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
      A.card = r * d + 1 ∧ IsL1Equilateral A) :
    ∀ M : ℝ, ∃ d : ℕ, 0 < d ∧ ∃ B : Finset (Fin d → UnitAddCircle),
      IsTorusEquilateral B ∧ M * d < B.card := by
  intro M
  obtain ⟨d, hd, A, hc, hA⟩ := h ⌈M⌉₊
  obtain ⟨B, hB, hBd⟩ := torus_transfer A hA
  refine ⟨d, hd, B, ⟨1 / 3, by norm_num, hBd⟩, ?_⟩
  rw [hB, hc]
  push_cast
  have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

end ChalmersZiegler2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open ChalmersZiegler2026 in
theorem solution (k : ℕ) :
    (∀ i < k, k * (2 ^ (2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i))) ^ 2
        ≤ 2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1)))) ∧
    2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1))) < 2 ^ (80 * ((2 * k + 2) * (k + 1))) ∧
    2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2 ∧ 2 * k ^ 2 + k ≤ 2 ^ (2 * k + 2) ∧
    (∀ i < k,
      16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i ≤ 18 * ((2 * k + 2) * (k + 1)) ∧
      2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)
        ≤ 2 * (80 * ((2 * k + 2) * (k + 1))) ∧
      2 * (80 * ((2 * k + 2) * (k + 1))) + (2 * k + 2)
        ≤ 13 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)) := by
  apply ChalmersZiegler2026.parameter_bounds_arch <;> assumption
