-- Prove2me | solution 1 for ScatPoly.Construction.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:26:21.302436+00:00
-- url     : https://prove2.me/submissions/dc3db517-a066-43cc-b195-473bd390c2d2

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model

namespace ScatAux34

lemma pow_odd_of_sq {F : Type*} [Field F] (q : ℕ) (hq : Odd q) (h : F) (hsq : h * h = 1) :
    h ^ q = h := by
  obtain ⟨a, rfl⟩ := hq
  rw [pow_succ, pow_mul, sq, hsq, one_pow, one_mul]

lemma c_ne {F : Type*} [Field F] (q t : ℕ) (hqodd : Odd q) (ht : 1 ≤ t) (two : (2 : F) ≠ 0)
    (h : F) (hh : h ^ (q ^ t + 1) = -1) : h ^ q ^ (t - 1) / h ^ q ≠ -1 := by
  intro hc
  have one_ne : (1 : F) ≠ -1 := by
    intro h1; apply two; linear_combination h1
  have h0 : h ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hh
    exact one_ne (by linear_combination 2 * hh)
  have hH : h ^ q ^ (t - 1) = -h ^ q := by
    rw [div_eq_iff (pow_ne_zero _ h0)] at hc; linear_combination hc
  set f : ℕ → F := fun k => h ^ q ^ k with hfdef
  have hf1 : ∀ k, f (k + 1) = f k ^ q := by
    intro k; simp only [hfdef]; rw [← pow_mul, ← pow_succ]
  have hF2 : f t * h = -1 := by
    simp only [hfdef]; rw [← pow_succ]; exact hh
  have hft : f t = -f 2 := by
    have : f t = f (t - 1 + 1) := by rw [Nat.sub_add_cancel ht]
    rw [this, hf1]
    simp only [hfdef] at hH ⊢
    rw [hH, hqodd.neg_pow, ← pow_mul, ← sq]
  have hF3 : f 2 * h = 1 := by
    have := hF2; rw [hft] at this; linear_combination -this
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
  have hH' : f (t - 1) = -h ^ q := hH
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hs | hs | hs | hs
  · -- t ≡ 0
    rw [hred, hs, f0] at hF2
    have h4 : h ^ 4 = 1 := by linear_combination (h * h - 1) * hF2
    obtain ⟨a, ha⟩ := hqodd
    have hq2 : q ^ 2 = 4 * (a * a + a) + 1 := by rw [ha]; ring
    have : f 2 = h := by
      simp only [hfdef]; rw [hq2, pow_succ, pow_mul, h4, one_pow, one_mul]
    rw [this] at hF3
    exact one_ne (by linear_combination hF2 - hF3)
  · -- t ≡ 1
    rw [hred, hs, f1] at hF2
    rw [hred, (by omega : (t - 1) % 4 = 0), f0] at hH'
    have hsq : h * h = 1 := by
      have := hF2; rw [show h ^ q = -h by linear_combination hH'] at this
      linear_combination -this
    have := pow_odd_of_sq q hqodd h hsq
    apply h0; apply (mul_eq_zero.mp (show (2 : F) * h = 0 by linear_combination hH' - this)).resolve_left two
  · -- t ≡ 2
    rw [hred, hs, hf2, inv_mul_cancel₀ h0] at hF2
    exact one_ne hF2
  · -- t ≡ 3
    rw [hred, hs, f3] at hF2
    rw [hred, (by omega : (t - 1) % 4 = 2), hf2] at hH'
    have e1 : h ^ q * h = -1 := by
      have := congrArg (· * h) hH'; simp only [inv_mul_cancel₀ h0] at this
      linear_combination this
    have e2 : (h⁻¹) ^ q = -h := by
      rw [inv_pow]; field_simp; linear_combination e1
    rw [e2] at hF2
    have hsq : h * h = 1 := by linear_combination -hF2
    have := pow_odd_of_sq q hqodd h hsq
    rw [this] at e1
    exact one_ne (by linear_combination e1 - hsq)

lemma decomp {F : Type*} [Field F] (S : Subfield F) (N : ℕ)
    (hmem : ∀ l, l ∈ S ↔ l ^ N = l) (hadd : ∀ x y : F, (x + y) ^ N = x ^ N + y ^ N)
    (hNN : ∀ x : F, (x ^ N) ^ N = x) (θ : F) (hθ : θ ^ N ≠ θ) :
    ∀ γ : F, ∃! lm : F × F, lm.1 ∈ S ∧ lm.2 ∈ S ∧ γ = lm.1 + lm.2 * θ := by
  intro γ
  have hsub : ∀ x y : F, (x - y) ^ N = x ^ N - y ^ N := by
    intro x y; have := hadd (x - y) y; rw [sub_add_cancel] at this; rw [this]; ring
  have hd : θ ^ N - θ ≠ 0 := sub_ne_zero.mpr hθ
  set μ := (γ ^ N - γ) / (θ ^ N - θ) with hμ
  have hμN : μ ^ N = μ := by
    rw [hμ, div_pow, hsub, hsub, hNN, hNN, ← neg_sub, ← neg_sub (θ ^ N), neg_div_neg_eq]
  have hμθ : μ * (θ ^ N - θ) = γ ^ N - γ := div_mul_cancel₀ _ hd
  refine ⟨(γ - μ * θ, μ), ⟨(hmem _).mpr ?_, (hmem _).mpr hμN, by ring⟩, ?_⟩
  · rw [hsub, mul_pow, hμN]; linear_combination -hμθ
  · rintro ⟨l', m'⟩ ⟨hl', hm', hγ'⟩
    simp only at hl' hm' hγ'
    have hl'N := (hmem _).mp hl'
    have hm'N := (hmem _).mp hm'
    have e : γ ^ N = l' + m' * θ ^ N := by rw [hγ', hadd, mul_pow, hl'N, hm'N]
    have hm : m' = μ := by
      rw [hμ, eq_div_iff hd]; rw [e, hγ']; ring
    subst hm
    ext
    · simp only; rw [hγ']; ring
    · rfl

end ScatAux34

open ScatPoly.Construction ScatCaps.LinearSets

theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1)
    (ρ τ : F) (hρ0 : ρ ≠ 0) (hτ0 : τ ≠ 0) (hρ : Rmap q t h ρ = 0) (hτ : Tmap q t h τ = 0) :
    ((∀ γ : F, ∃! lm : F × F, lm.1 ∈ subfieldOf F p r t ∧ lm.2 ∈ subfieldOf F p r t ∧
        γ = lm.1 + lm.2 * ρ) ∧
      (∀ γ : F, ∃! lm : F × F, lm.1 ∈ subfieldOf F p r t ∧ lm.2 ∈ subfieldOf F p r t ∧
        γ = lm.1 + lm.2 * τ)) ∧
    (τ = h ^ q ^ (t - 1) / h ^ q * ρ →
      ∀ γ l₁ μ₁ : F, l₁ ∈ subfieldOf F p r t → μ₁ ∈ subfieldOf F p r t → γ = l₁ + μ₁ * ρ →
        l₁ + μ₁ * ρ * (1 - h ^ q ^ (t - 1) / h ^ q) ∈ subfieldOf F p r t ∧
        γ = (l₁ + μ₁ * ρ * (1 - h ^ q ^ (t - 1) / h ^ q)) + μ₁ * τ) := by
  classical
  set N := q ^ t with hNdef
  have hpp := (Fact.out : p.Prime)
  have hNp : N = p ^ (r * t) := by rw [hNdef, hq, ← pow_mul]
  have hqodd : Odd q := by rw [hq]; exact hp.pow
  have two : (2 : F) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
    rw [CharP.cast_eq_zero_iff F p] at this
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this
    rw [hp2] at hp; exact (Nat.not_even_iff_odd.mpr hp) even_two
  have hmem : ∀ l, l ∈ subfieldOf F p r t ↔ l ^ N = l := by
    intro l
    unfold subfieldOf
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hNp]
    rfl
  have hadd : ∀ x y : F, (x + y) ^ N = x ^ N + y ^ N := by
    intro x y; rw [hNp]; exact add_pow_char_pow x y p (r * t)
  have hNN : ∀ x : F, (x ^ N) ^ N = x := by
    intro x
    rw [← pow_mul, show N * N = Fintype.card F by rw [hcard, hNdef, ← pow_add]; ring_nf]
    exact FiniteField.pow_card x
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hh
    exact two (by linear_combination 2 * hh)
  set c := h ^ q ^ (t - 1) / h ^ q with hc
  have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hh0)
  have hcne : c ≠ -1 := ScatAux34.c_ne q t hqodd (by omega) two h hh
  have hcN : c ^ (N + 1) = 1 := by
    have e1 : (h ^ q ^ (t - 1)) ^ (N + 1) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hh]
      exact (Odd.pow hqodd).neg_one_pow
    have e2 : (h ^ q) ^ (N + 1) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hh]
      exact hqodd.neg_one_pow
    rw [hc, div_pow, e1, e2]; norm_num
  have hcNi : c ^ N = c⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hcN)
  have hρN : ρ ^ N = -c * ρ := by
    have : ρ ^ N + c * ρ = 0 := hρ
    linear_combination this
  have hτN : τ ^ N = -c⁻¹ * τ := by
    have : τ ^ N + h ^ q / h ^ q ^ (t - 1) * τ = 0 := hτ
    rw [← inv_div, ← hc] at this
    linear_combination this
  have hρne : ρ ^ N ≠ ρ := by
    intro e; rw [hρN] at e
    apply hcne
    have : (c + 1) * ρ = 0 := by linear_combination -e
    linear_combination (mul_eq_zero.mp this).resolve_right hρ0
  have hτne : τ ^ N ≠ τ := by
    intro e; rw [hτN] at e
    apply hcne
    have : (c⁻¹ + 1) * τ = 0 := by linear_combination -e
    have h1 : c⁻¹ = -1 := by linear_combination (mul_eq_zero.mp this).resolve_right hτ0
    rw [← inv_inv c, h1]; norm_num
  refine ⟨⟨ScatAux34.decomp _ N hmem hadd hNN ρ hρne,
    ScatAux34.decomp _ N hmem hadd hNN τ hτne⟩, ?_⟩
  intro hτc γ l₁ μ₁ hl hμ hγ
  refine ⟨(hmem _).mpr ?_, by rw [hγ, hτc]; ring⟩
  have hsub : ∀ x y : F, (x - y) ^ N = x ^ N - y ^ N := by
    intro x y; have := hadd (x - y) y; rw [sub_add_cancel] at this; rw [this]; ring
  rw [hadd, mul_pow, mul_pow, hsub, one_pow, (hmem _).mp hl, (hmem _).mp hμ, hρN, hcNi]
  field_simp
  ring
