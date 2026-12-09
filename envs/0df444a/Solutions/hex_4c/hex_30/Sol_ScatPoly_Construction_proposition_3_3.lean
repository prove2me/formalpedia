-- Prove2me | solution 1 for ScatPoly.Construction.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:26:22.506487+00:00
-- url     : https://prove2.me/submissions/fc64a3ad-ab72-4fb5-9560-4c007084246f

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model

namespace ScatAux33

lemma pow_odd_of_sq {F : Type*} [Field F] (q : ℕ) (hq : Odd q) (h : F) (hsq : h * h = 1) :
    h ^ q = h := by
  obtain ⟨a, rfl⟩ := hq
  rw [pow_succ, pow_mul, sq, hsq, one_pow, one_mul]

lemma no_inv {F : Type*} [Field F] (q t : ℕ) (hqodd : Odd q) (two : (2 : F) ≠ 0)
    (h : F) (hh : h ^ (q ^ t + 1) = -1) (h2 : h ^ (q ^ 2) * h = 1) : False := by
  have one_ne : (1 : F) ≠ -1 := by
    intro h1; apply two; linear_combination h1
  have h0 : h ≠ 0 := by
    intro h0; rw [h0] at h2; simp at h2
  set f : ℕ → F := fun k => h ^ q ^ k with hfdef
  have hf1 : ∀ k, f (k + 1) = f k ^ q := by
    intro k; simp only [hfdef]; rw [← pow_mul, ← pow_succ]
  have hF2 : f t * h = -1 := by
    simp only [hfdef]; rw [← pow_succ]; exact hh
  have hF3 : f 2 * h = 1 := h2
  have hf2 : f 2 = h⁻¹ := eq_inv_of_mul_eq_one_left hF3
  have hf4 : f 4 = h := by
    have : f 4 = f 2 ^ (q ^ 2) := by
      simp only [hfdef]; rw [← pow_mul, ← pow_add]
    rw [this, hf2, inv_pow]
    have : (h ^ q ^ 2) = f 2 := rfl
    rw [this, hf2, inv_inv]
  have hper : ∀ k, f (k + 4) = f k := by
    intro k
    have : f (k + 4) = f 4 ^ (q ^ k) := by
      simp only [hfdef]; rw [← pow_mul, ← pow_add, add_comm]
    rw [this, hf4]
  have hmod : ∀ m r, f (r + 4 * m) = f r := by
    intro m; induction m with
    | zero => intro r; rfl
    | succ m ih => intro r; rw [show r + 4 * (m + 1) = (r + 4 * m) + 4 by ring, hper, ih]
  have hred : ∀ k, f k = f (k % 4) := by
    intro k; conv_lhs => rw [← Nat.mod_add_div k 4]
    exact hmod _ _
  have f0 : f 0 = h := by simp [hfdef]
  have f1 : f 1 = h ^ q := by simp [hfdef]
  have f3 : f 3 = (h⁻¹) ^ q := by rw [hf1, hf2]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hs | hs | hs | hs
  · rw [hred, hs, f0] at hF2
    have h4 : h ^ 4 = 1 := by linear_combination (h * h - 1) * hF2
    obtain ⟨a, ha⟩ := hqodd
    have hq2 : q ^ 2 = 4 * (a * a + a) + 1 := by rw [ha]; ring
    have : f 2 = h := by
      simp only [hfdef]; rw [hq2, pow_succ, pow_mul, h4, one_pow, one_mul]
    rw [this] at hF3
    exact one_ne (by linear_combination hF2 - hF3)
  · rw [hred, hs, f1] at hF2
    have e1 : h ^ q = -h⁻¹ := by field_simp; linear_combination hF2
    have : f 2 = h := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, hf1, f1, e1, hqodd.neg_pow, inv_pow, e1, inv_neg,
        inv_inv, neg_neg]
    rw [this] at hF3
    have := pow_odd_of_sq q hqodd h hF3
    rw [this] at hF2
    exact one_ne (by linear_combination hF2 - hF3)
  · rw [hred, hs, hf2, inv_mul_cancel₀ h0] at hF2
    exact one_ne hF2
  · rw [hred, hs, f3, inv_pow] at hF2
    have e1 : h ^ q = -h := by
      have hq0 : h ^ q ≠ 0 := pow_ne_zero _ h0
      field_simp at hF2; linear_combination hF2
    have : f 2 = h := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, hf1, f1, e1, hqodd.neg_pow, e1, neg_neg]
    rw [this] at hF3
    have := pow_odd_of_sq q hqodd h hF3
    apply h0
    exact (mul_eq_zero.mp (show (2 : F) * h = 0 by linear_combination e1 - this)).resolve_left two

lemma not_neg {F : Type*} [Field F] (q t : ℕ) (hqodd : Odd q) (ht : 2 ≤ t) (two : (2 : F) ≠ 0)
    (h : F) (hh : h ^ (q ^ t + 1) = -1) : h ^ q ^ (t - 2) ≠ -h := by
  intro e
  apply no_inv q t hqodd two h hh
  have : h ^ q ^ t = (h ^ q ^ (t - 2)) ^ (q ^ 2) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel ht]
  rw [e, (hqodd.pow).neg_pow] at this
  rw [pow_succ, this] at hh
  linear_combination -hh

lemma eig {F : Type*} [Field F] (N : ℕ) (hadd : ∀ x y : F, (x + y) ^ N = x ^ N + y ^ N)
    (hNN : ∀ x : F, (x ^ N) ^ N = x) (e1 e2 : F) (hne : e1 ≠ e2)
    (h1 : e1 ^ N * e1 = 1) (h2 : e2 ^ N * e2 = 1) (P Q : F → Prop)
    (hP : ∀ a, P a ↔ a ^ N = e1 * a) (hQ : ∀ a, Q a ↔ a ^ N = e2 * a) :
    ∀ x : F, ∃! ab : F × F, P ab.1 ∧ Q ab.2 ∧ ab.1 + ab.2 = x := by
  intro x
  have hsub : ∀ x y : F, (x - y) ^ N = x ^ N - y ^ N := by
    intro x y; have := hadd (x - y) y; rw [sub_add_cancel] at this; rw [this]; ring
  have hd : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  have e10 : e1 ≠ 0 := by rintro rfl; simp at h1
  have e20 : e2 ≠ 0 := by rintro rfl; simp at h2
  have h1' : e1 ^ N = e1⁻¹ := eq_inv_of_mul_eq_one_left h1
  have h2' : e2 ^ N = e2⁻¹ := eq_inv_of_mul_eq_one_left h2
  refine ⟨((x ^ N - e2 * x) / (e1 - e2), (e1 * x - x ^ N) / (e1 - e2)), ⟨(hP _).mpr ?_, (hQ _).mpr ?_, ?_⟩, ?_⟩
  · simp only
    rw [div_pow, hsub, hsub, mul_pow, hNN, h1', h2']
    have : e1⁻¹ - e2⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => hne (inv_injective h))
    field_simp
    ring
  · simp only
    rw [div_pow, hsub, hsub, mul_pow, hNN, h1', h2']
    have : e1⁻¹ - e2⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => hne (inv_injective h))
    field_simp
    ring
  · simp only; field_simp; ring
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    simp only at ha hb hab
    rw [hP] at ha; rw [hQ] at hb
    have hxN : x ^ N = e1 * a + e2 * b := by rw [← hab, hadd, ha, hb]
    have hb' : b = x - a := by rw [← hab]; ring
    have ha' : a = (x ^ N - e2 * x) / (e1 - e2) := by
      rw [eq_div_iff hd, hxN, hb']; ring
    ext
    · exact ha'
    · simp only; rw [hb', ha']; field_simp; ring

end ScatAux33

open ScatPoly.Construction

theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1) :
    (∀ x : F, ∃! ab : F × F, Lmap q t h ab.1 = 0 ∧ Mmap q t h ab.2 = 0 ∧ ab.1 + ab.2 = x) ∧
    (∀ x : F, ∃! ab : F × F,
      ab.1 ∈ Set.range (Lmap q t h) ∧ ab.2 ∈ Set.range (Mmap q t h) ∧ ab.1 + ab.2 = x) := by
  classical
  have hpp := (Fact.out : p.Prime)
  have hqodd : Odd q := by rw [hq]; exact hp.pow
  have hq0 : q ≠ 0 := by rintro rfl; simp at hqodd
  have two : (2 : F) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
    rw [CharP.cast_eq_zero_iff F p] at this
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this
    rw [hp2] at hp; exact (Nat.not_even_iff_odd.mpr hp) even_two
  have hfa : ∀ k (x y : F), (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k := by
    intro k x y; rw [hq, ← pow_mul]; exact add_pow_char_pow x y p (r * k)
  have hfs : ∀ k (x y : F), (x - y) ^ q ^ k = x ^ q ^ k - y ^ q ^ k := by
    intro k x y; rw [hq, ← pow_mul]; exact sub_pow_char_pow x y (r * k)
  have hc2 : ∀ x : F, x ^ q ^ (2 * t) = x := by
    intro x; rw [← hcard]; exact FiniteField.pow_card x
  have hpp' : ∀ (x : F) a b, (x ^ q ^ a) ^ q ^ b = x ^ q ^ (a + b) := by
    intro x a b; rw [← pow_mul, ← pow_add]
  have hC : ∀ (x : F) k, x ^ q ^ (2 * t + k) = x ^ q ^ k := by
    intro x k; rw [pow_add, pow_mul, hc2]
  have hq1 : ∀ x : F, x ^ q = x ^ q ^ 1 := fun x => by rw [pow_one]
  have hNN : ∀ x : F, (x ^ q ^ t) ^ q ^ t = x := by
    intro x; rw [hpp', show t + t = 2 * t by ring, hc2]
  have h2N : (2 : F) ^ q ^ t = 2 := by
    have := hfa t 1 1; rw [one_pow, one_add_one_eq_two] at this; exact this
  have h0 : h ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hh
    exact two (by linear_combination 2 * hh)
  have hNodd : Odd (q ^ t) := hqodd.pow
  have hNeven : Even (q ^ t + 1) := hNodd.add_one
  set N := q ^ t with hNdef
  set κ := h / h ^ q ^ (t + 1) with hκ
  set μ := h / h ^ q ^ (2 * t - 1) with hμ
  have hκ0 : κ ≠ 0 := div_ne_zero h0 (pow_ne_zero _ h0)
  have hμ0 : μ ≠ 0 := div_ne_zero h0 (pow_ne_zero _ h0)
  have hrat : ∀ k, (h / h ^ q ^ k) ^ (N + 1) = 1 := by
    intro k
    have e : (h ^ q ^ k) ^ (N + 1) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hh]; exact (hqodd.pow).neg_one_pow
    rw [div_pow, e, hh]; norm_num
  have hκN : κ ^ (N + 1) = 1 := hrat _
  have hμN : μ ^ (N + 1) = 1 := hrat _
  have hκ' : κ ^ N * κ = 1 := by rw [← pow_succ]; exact hκN
  have hμ' : μ ^ N * μ = 1 := by rw [← pow_succ]; exact hμN
  have hadd : ∀ x y : F, (x + y) ^ N = x ^ N + y ^ N := hfa t
  -- the forbidden relation
  have hnn := ScatAux33.not_neg q t hqodd (by omega) two h hh
  constructor
  · -- kernels
    set e1 := (κ⁻¹) ^ q ^ (2 * t - 1) with he1
    set e2 := (-μ⁻¹) ^ q ^ (t + 1) with he2
    have he1q : e1 ^ q = κ⁻¹ := by
      rw [hq1 (e1), he1, hpp', show 2 * t - 1 + 1 = 2 * t by omega, hc2]
    have he2q : e2 ^ q ^ (t - 1) = -μ⁻¹ := by
      rw [he2, hpp', show t + 1 + (t - 1) = 2 * t + 0 by omega, hC, pow_zero, pow_one]
    have hLk : ∀ a, Lmap q t h a = 0 ↔ a ^ N = e1 * a := by
      intro a
      have : Lmap q t h a = -κ * (a ^ N - e1 * a) ^ q := by
        rw [hq1 (a ^ N - e1 * a), hfs, mul_pow, pow_one, he1q, hNdef, ← pow_mul, ← pow_succ]
        show a ^ q - κ * a ^ q ^ (t + 1) = _
        field_simp
        ring
      rw [this, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hκ0), pow_eq_zero_iff hq0, sub_eq_zero]
    have hMk : ∀ b, Mmap q t h b = 0 ↔ b ^ N = e2 * b := by
      intro b
      have : Mmap q t h b = μ * (b ^ N - e2 * b) ^ q ^ (t - 1) := by
        rw [hfs, mul_pow, he2q, hNdef, hpp', show t + (t - 1) = 2 * t - 1 by omega]
        show b ^ q ^ (t - 1) + μ * b ^ q ^ (2 * t - 1) = _
        field_simp
        ring
      rw [this, mul_eq_zero, or_iff_right hμ0, pow_eq_zero_iff (by positivity), sub_eq_zero]
    have h1 : e1 ^ N * e1 = 1 := by
      rw [← pow_succ, he1, ← pow_mul, mul_comm, pow_mul, inv_pow, hκN, inv_one, one_pow]
    have h2 : e2 ^ N * e2 = 1 := by
      rw [← pow_succ, he2, ← pow_mul, mul_comm, pow_mul, hNeven.neg_pow, inv_pow, hμN, inv_one,
        one_pow]
    have hne : e1 ≠ e2 := by
      intro e
      have e' : e1 ^ q ^ (t - 1) = e2 ^ q ^ (t - 1) := by rw [e]
      rw [he2q, he1, hpp', show 2 * t - 1 + (t - 1) = 2 * t + (t - 2) by omega, hC, hκ,
        inv_div, hμ, inv_div, div_pow, hpp', show t + 1 + (t - 2) = 2 * t - 1 by omega] at e'
      have hX : h ^ q ^ (2 * t - 1) ≠ 0 := pow_ne_zero _ h0
      have hY : h ^ q ^ (t - 2) ≠ 0 := pow_ne_zero _ h0
      field_simp at e'
      exact hnn (by linear_combination e')
    exact ScatAux33.eig N hadd hNN e1 e2 hne h1 h2 _ _ hLk hMk
  · -- images
    have hLi : ∀ z, z ∈ Set.range (Lmap q t h) ↔ z ^ N = (-κ ^ N) * z := by
      intro z
      constructor
      · rintro ⟨a, rfl⟩
        show (a ^ q - κ * a ^ q ^ (t + 1)) ^ N = -κ ^ N * (a ^ q - κ * a ^ q ^ (t + 1))
        rw [hNdef, hfs, mul_pow, hq1 a, hpp', hpp', show 1 + t = t + 1 by ring,
          show t + 1 + t = 2 * t + 1 by ring, hC, ← hNdef]
        linear_combination (-a ^ q ^ (t + 1)) * hκ'
      · intro hz
        refine ⟨(z / 2) ^ q ^ (2 * t - 1), ?_⟩
        show ((z / 2) ^ q ^ (2 * t - 1)) ^ q - κ * ((z / 2) ^ q ^ (2 * t - 1)) ^ q ^ (t + 1) = z
        rw [hq1 ((z / 2) ^ q ^ (2 * t - 1)), hpp', hpp', show 2 * t - 1 + 1 = 2 * t + 0 by omega,
          show 2 * t - 1 + (t + 1) = 2 * t + t by omega, hC, hC, pow_zero, pow_one, ← hNdef,
          div_pow, h2N, hz]
        linear_combination (z / 2) * hκ' + z * (inv_mul_cancel₀ two)
    have hMi : ∀ z, z ∈ Set.range (Mmap q t h) ↔ z ^ N = μ ^ N * z := by
      intro z
      constructor
      · rintro ⟨b, rfl⟩
        show (b ^ q ^ (t - 1) + μ * b ^ q ^ (2 * t - 1)) ^ N = μ ^ N * (b ^ q ^ (t - 1) + μ * b ^ q ^ (2 * t - 1))
        rw [hNdef, hfa, mul_pow, hpp', hpp', show t - 1 + t = 2 * t - 1 by omega,
          show 2 * t - 1 + t = 2 * t + (t - 1) by omega, hC, ← hNdef]
        linear_combination (-b ^ q ^ (2 * t - 1)) * hμ'
      · intro hz
        refine ⟨(z / 2) ^ q ^ (t + 1), ?_⟩
        show ((z / 2) ^ q ^ (t + 1)) ^ q ^ (t - 1) + μ * ((z / 2) ^ q ^ (t + 1)) ^ q ^ (2 * t - 1) = z
        rw [hpp', hpp', show t + 1 + (t - 1) = 2 * t + 0 by omega,
          show t + 1 + (2 * t - 1) = 2 * t + t by omega, hC, hC, pow_zero, pow_one, ← hNdef,
          div_pow, h2N, hz]
        linear_combination (z / 2) * hμ' + z * (inv_mul_cancel₀ two)
    have h1 : (-κ ^ N) ^ N * (-κ ^ N) = 1 := by
      rw [← pow_succ, hNeven.neg_pow, ← pow_mul, mul_comm, pow_mul, hκN, one_pow]
    have h2 : (μ ^ N) ^ N * μ ^ N = 1 := by
      rw [← pow_succ, ← pow_mul, mul_comm, pow_mul, hμN, one_pow]
    have hne : -κ ^ N ≠ μ ^ N := by
      intro e
      have e' : (-κ ^ N) ^ N = (μ ^ N) ^ N := by rw [e]
      rw [hNodd.neg_pow, hNN, hNN, hκ, hμ] at e'
      have hX : h ^ q ^ (2 * t - 1) ≠ 0 := pow_ne_zero _ h0
      have hY : h ^ q ^ (t + 1) ≠ 0 := pow_ne_zero _ h0
      field_simp at e'
      have e2 : (-h ^ q ^ (2 * t - 1)) ^ q ^ (t - 1) = (h ^ q ^ (t + 1)) ^ q ^ (t - 1) := by rw [e']
      rw [(hqodd.pow).neg_pow, hpp', hpp', show 2 * t - 1 + (t - 1) = 2 * t + (t - 2) by omega,
        show t + 1 + (t - 1) = 2 * t + 0 by omega, hC, hC, pow_zero, pow_one] at e2
      exact hnn (by linear_combination -e2)
    exact ScatAux33.eig N hadd hNN _ _ hne h1 h2 _ _ hLi hMi
