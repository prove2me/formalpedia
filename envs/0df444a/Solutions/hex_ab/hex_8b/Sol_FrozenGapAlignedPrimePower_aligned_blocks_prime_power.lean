-- Prove2me | solution 1 for FrozenGapAlignedPrimePower.aligned_blocks_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:29:07.835833+00:00
-- url     : https://prove2.me/submissions/e2c5b3ff-5c3f-4d6b-be7a-9d52d58240e2

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Aligned masks of prime-power length: unconditional exclusion

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `X`, `Y` be words with
the same letter counts, slope `A = 3^p`, denominator `D = 2^K`, `A < D`, and intercepts
`B_X = 2^K F_X(0)`, `B_Y = 2^K F_Y(0)`, `c = B_Y - B_X`. Main result
(`aligned_blocks_prime_power`): for a prime `q` and `r ≥ 1` such that every prime factor of `|c|`
is below `q^r`, and outside the edge case `q = D - A`, `q ∣ c`, a mask `v` of length `q^r`
(`true ↦ Y`, `false ↦ X`) whose expanded word has an integer fixed point has period `q^(r-1)`.

Proof. The prime-power support theorem (proved here in full) shows that `M = Φ_{q^r}(D, A)` has
all prime factors `≡ 1 (mod q^r)` apart from `q`, which occurs at most once and only if
`q ∣ D - A`; so `gcd(M, c) ∈ {1, q}` and `gcd(M, c) < D - A` (using `D - A ≥ 2`, as
`3^p + 1 ≢ 0 (mod 8)`). The block-period obstruction `aligned_blocks_period` (proved here in full)
then gives period `q^(r-1)`.

The rotation-carry method follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles
do not exist", Discrete Mathematics (2026).
-/



namespace FrozenGapPrimePowerSupport

lemma natCast_zero_iff (a b : ℕ) : ((a : ℕ) : ZMod b) = 0 ↔ b ∣ a :=
  CharP.cast_eq_zero_iff (ZMod b) b a

theorem M_eq (q m D A : ℕ) :
    ∑ j ∈ Finset.range q, D ^ (j * m) * A ^ ((q - 1 - j) * m) =
      ∑ j ∈ Finset.range q, (D ^ m) ^ j * (A ^ m) ^ (q - 1 - j) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← pow_mul, mul_comm m j, mul_comm m (q - 1 - j)]

theorem sum_zero_left {R : Type} [CommRing R] (a : R) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (0 : R) ^ j * a ^ (n - 1 - j) = a ^ (n - 1) := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [zero_pow hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem sum_zero_right {R : Type} [CommRing R] (d : R) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, d ^ j * (0 : R) ^ (n - 1 - j) = d ^ (n - 1) := by
  rw [Finset.sum_eq_single (n - 1)]
  · rw [Nat.sub_self, pow_zero, mul_one]
  · intro j hj hne
    have := Finset.mem_range.mp hj
    rw [zero_pow (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem hom_sum {F : Type} [Field F] (a d : F) (ha : a ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, d ^ j * a ^ (n - 1 - j) =
      a ^ (n - 1) * ∑ j ∈ Finset.range n, (d * a⁻¹) ^ j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have e : a ^ (n - 1) = a ^ (n - 1 - j) * a ^ j := by
    rw [← pow_add]
    congr 1
    omega
  rw [e, mul_pow, inv_pow,
    show a ^ (n - 1 - j) * a ^ j * (d ^ j * (a ^ j)⁻¹) =
      d ^ j * a ^ (n - 1 - j) * (a ^ j * (a ^ j)⁻¹) by ring,
    mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]

/-- A prime dividing `M` divides neither `2^K` nor `3^p`. -/
theorem units_of_dvd (ℓ q m K p : ℕ) (hℓ : ℓ.Prime) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h : ℓ ∣ ∑ j ∈ Finset.range q, ((2 ^ K) ^ m) ^ j * ((3 ^ p) ^ m) ^ (q - 1 - j)) :
    (2 : ZMod ℓ) ^ K ≠ 0 ∧ (3 : ZMod ℓ) ^ p ≠ 0 := by
  haveI := Fact.mk hℓ
  have hM := (natCast_zero_iff _ ℓ).mpr h
  push_cast at hM
  have h2 : (2 : ZMod ℓ) ^ K = 0 → ℓ = 2 := by
    intro h0
    have h0' : ((2 ^ K : ℕ) : ZMod ℓ) = 0 := by push_cast; exact h0
    rw [natCast_zero_iff] at h0'
    exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h0')
  have h3 : (3 : ZMod ℓ) ^ p = 0 → ℓ = 3 := by
    intro h0
    have h0' : ((3 ^ p : ℕ) : ZMod ℓ) = 0 := by push_cast; exact h0
    rw [natCast_zero_iff] at h0'
    exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h0')
  constructor
  · intro hD
    have hA : (3 : ZMod ℓ) ^ p ≠ 0 := fun hA => by
      have := h2 hD
      have := h3 hA
      omega
    rw [hD, zero_pow (by omega), sum_zero_left _ _ hq] at hM
    exact pow_ne_zero _ (pow_ne_zero _ hA) hM
  · intro hA
    have hD : (2 : ZMod ℓ) ^ K ≠ 0 := fun hD => by
      have := h2 hD
      have := h3 hA
      omega
    rw [hA, zero_pow (by omega), sum_zero_right _ _ hq] at hM
    exact pow_ne_zero _ (pow_ne_zero _ hD) hM

/-- Part 1: a prime `ℓ ≠ q` dividing `M` has `q^r ∣ ℓ - 1`. -/
theorem support (q r K p ℓ : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hℓ : ℓ.Prime) (hne : ℓ ≠ q)
    (h : ℓ ∣ ∑ j ∈ Finset.range q,
      ((2 ^ K) ^ q ^ (r - 1)) ^ j * ((3 ^ p) ^ q ^ (r - 1)) ^ (q - 1 - j)) :
    q ^ r ∣ ℓ - 1 := by
  haveI := Fact.mk hℓ
  have hm : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ hq.pos
  obtain ⟨hD, hA⟩ := units_of_dvd ℓ q _ K p hℓ hq.one_lt.le hm h
  have hM := (natCast_zero_iff _ ℓ).mpr h
  push_cast at hM
  set x : ZMod ℓ := (2 : ZMod ℓ) ^ K * ((3 : ZMod ℓ) ^ p)⁻¹ with hxdef
  have hx0 : x ≠ 0 := mul_ne_zero hD (inv_ne_zero hA)
  have hAm : ((3 : ZMod ℓ) ^ p) ^ q ^ (r - 1) ≠ 0 := pow_ne_zero _ hA
  rw [hom_sum _ _ hAm] at hM
  have hy : ∑ j ∈ Finset.range q, (x ^ q ^ (r - 1)) ^ j = 0 := by
    have h' := (mul_eq_zero.mp hM).resolve_left (pow_ne_zero _ hAm)
    rw [hxdef, mul_pow, inv_pow]
    exact h'
  have hq0 : (q : ZMod ℓ) ≠ 0 := by
    rw [Ne, natCast_zero_iff]
    intro hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hdvd)
  have hy1 : x ^ q ^ (r - 1) ≠ 1 := by
    intro h1
    rw [h1] at hy
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hy
    exact hq0 hy
  have hyq : (x ^ q ^ (r - 1)) ^ q = 1 := by
    have := geom_sum_mul (x ^ q ^ (r - 1)) q
    rw [hy, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hxr : x ^ q ^ r = 1 := by
    rw [← hyq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hr]
  have hord : orderOf x = q ^ r := by
    obtain ⟨i, hi, hie⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one hxr)
    rcases Nat.lt_or_ge i r with hlt | hge
    · exfalso
      apply hy1
      rw [← orderOf_dvd_iff_pow_eq_one, hie]
      exact pow_dvd_pow q (by omega)
    · rw [hie, show i = r by omega]
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

/-- `(a + e t)^j a = a^(j+1) + j e t a^j` when `e^2 = 0`. -/
theorem binom_sq_zero {R : Type} [CommRing R] (a e t : R) (he : e ^ 2 = 0) (j : ℕ) :
    (a + e * t) ^ j * a = a ^ (j + 1) + (j : R) * e * t * a ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : (a + e * t) ^ (j + 1) * a = (a + e * t) * ((a + e * t) ^ j * a) := by ring
    rw [this, ih]
    push_cast
    linear_combination (j * t ^ 2 * a ^ j) * he

/-- Part 2: `q^2 ∤ M`. -/
theorem not_sq_dvd (q r K p : ℕ) (hq : q.Prime) (hK : 1 ≤ K) :
    ¬ q ^ 2 ∣ ∑ j ∈ Finset.range q,
      ((2 ^ K) ^ q ^ (r - 1)) ^ j * ((3 ^ p) ^ q ^ (r - 1)) ^ (q - 1 - j) := by
  intro h2
  haveI := Fact.mk hq
  have hm : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ hq.pos
  have h1 := (dvd_pow_self q two_ne_zero).trans h2
  obtain ⟨hD, hA⟩ := units_of_dvd q q _ K p hq hq.one_lt.le hm h1
  -- `q` is odd
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply hD
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ, show (2 : ZMod 2) = 0 from rfl, mul_zero]
  obtain ⟨s, hs⟩ := hq.odd_of_ne_two hq2
  -- modulo `q`: `D ≡ A`
  have hM := (natCast_zero_iff _ q).mpr h1
  push_cast at hM
  rw [ZMod.pow_card_pow, ZMod.pow_card_pow, hom_sum _ _ hA] at hM
  have hsum := (mul_eq_zero.mp hM).resolve_left (pow_ne_zero _ hA)
  have hx1 : (2 : ZMod q) ^ K * ((3 : ZMod q) ^ p)⁻¹ = 1 := by
    by_contra hx
    have := geom_sum_mul ((2 : ZMod q) ^ K * ((3 : ZMod q) ^ p)⁻¹) q
    rw [hsum, zero_mul, ZMod.pow_card] at this
    exact hx (sub_eq_zero.mp this.symm)
  have hDA : (2 : ZMod q) ^ K = (3 : ZMod q) ^ p := by
    rw [mul_inv_eq_one₀ hA] at hx1
    exact hx1
  -- name the two powers as natural numbers, so that later steps only see atoms
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = (2 ^ K) ^ q ^ (r - 1) := ⟨_, rfl⟩
  obtain ⟨An, hAn⟩ : ∃ An : ℕ, An = (3 ^ p) ^ q ^ (r - 1) := ⟨_, rfl⟩
  have hlift : (((Dn : ℤ) - (An : ℤ) : ℤ) : ZMod q) = 0 := by
    rw [hDn, hAn]
    push_cast
    rw [hDA, sub_self]
  rw [CharP.intCast_eq_zero_iff (ZMod q) q] at hlift
  obtain ⟨t, ht⟩ := hlift
  -- modulo `q^2`
  set R := ZMod (q ^ 2)
  have he : ((q : R)) ^ 2 = 0 := by
    have : ((q ^ 2 : ℕ) : R) = 0 := ZMod.natCast_self _
    rw [Nat.cast_pow] at this
    exact this
  rw [← hDn, ← hAn] at h2
  have hM2 := (natCast_zero_iff _ (q ^ 2)).mpr h2
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at hM2
  obtain ⟨a, ha⟩ : ∃ a : R, a = (An : R) := ⟨_, rfl⟩
  obtain ⟨d, hd0⟩ : ∃ d : R, d = (Dn : R) := ⟨_, rfl⟩
  obtain ⟨e, he0⟩ : ∃ e : R, e = (q : R) := ⟨_, rfl⟩
  obtain ⟨tt, htt⟩ : ∃ tt : R, tt = (t : R) := ⟨_, rfl⟩
  have hd : d = a + e * tt := by
    have h := congrArg (Int.cast : ℤ → R) ht
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h
    rw [hd0, ha, he0, htt]
    linear_combination h
  rw [← hd0, ← ha] at hM2
  rw [← he0] at he
  rw [hd] at hM2
  have hsumj : (∑ j ∈ Finset.range q, j) = q * s := by
    have h2s := Finset.sum_range_id_mul_two q
    rw [hs, show 2 * s + 1 - 1 = 2 * s by omega] at h2s
    rw [hs]
    nlinarith
  have hkey : (∑ j ∈ Finset.range q, (a + e * tt) ^ j * a ^ (q - 1 - j)) * a =
      e * a ^ q := by
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range q, (a + e * tt) ^ j * a ^ (q - 1 - j) * a =
        a ^ q + (j : R) * (e * tt * a ^ (q - 1)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hb := binom_sq_zero a e tt he j
      have e1 : a ^ (j + 1) * a ^ (q - 1 - j) = a ^ q := by
        rw [← pow_add]
        congr 1
        omega
      have e2 : a ^ j * a ^ (q - 1 - j) = a ^ (q - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc (a + e * tt) ^ j * a ^ (q - 1 - j) * a
          = ((a + e * tt) ^ j * a) * a ^ (q - 1 - j) := by ring
        _ = (a ^ (j + 1) + (j : R) * e * tt * a ^ j) * a ^ (q - 1 - j) := by rw [hb]
        _ = a ^ (j + 1) * a ^ (q - 1 - j) +
              (j : R) * (e * tt * (a ^ j * a ^ (q - 1 - j))) := by ring
        _ = a ^ q + (j : R) * (e * tt * a ^ (q - 1)) := by rw [e1, e2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, hsumj, Nat.cast_mul, ← he0]
    linear_combination ((s : R) * tt * a ^ (q - 1)) * he
  rw [hM2, zero_mul] at hkey
  -- `q a^q ≡ 0 (mod q^2)` is impossible
  have hz : ((q * An ^ q : ℕ) : R) = 0 := by
    rw [Nat.cast_mul, Nat.cast_pow, ← ha, ← he0]
    exact hkey.symm
  rw [natCast_zero_iff, pow_two] at hz
  have hz' := Nat.dvd_of_mul_dvd_mul_left hq.pos hz
  rw [hAn] at hz'
  have h3 : q ∣ 3 ^ p := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hz')
  apply hA
  have : ((3 ^ p : ℕ) : ZMod q) = 0 := (natCast_zero_iff _ q).mpr h3
  push_cast at this
  exact this

/-- Part 3: the gcd with an integer whose prime factors are all `< q^r` divides `q`. -/
theorem gcd_dvd (q r M : ℕ)
    (hsupp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q → ℓ ∣ M → q ^ r ∣ ℓ - 1) (hsq : ¬ q ^ 2 ∣ M)
    (c : ℤ) (hc : c ≠ 0) (hsmall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ c.natAbs → ℓ < q ^ r) :
    Nat.gcd M c.natAbs ∣ q := by
  have hg0 : Nat.gcd M c.natAbs ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hc)).ne'
  have hu : ∀ {d : ℕ}, d.Prime → d ∣ Nat.gcd M c.natAbs → d = q := by
    intro d hd hdg
    by_contra hne
    have h1 := hsupp d hd hne (hdg.trans (Nat.gcd_dvd_left _ _))
    have h2 := hsmall d hd (hdg.trans (Nat.gcd_dvd_right _ _))
    have h3 := Nat.le_of_dvd (by have := hd.two_le; omega) h1
    have := hd.two_le
    omega
  obtain ⟨v, hv⟩ : ∃ v, Nat.gcd M c.natAbs = q ^ v :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hg0 hu⟩
  rw [hv]
  rcases Nat.lt_or_ge v 2 with hv2 | hv2
  · calc q ^ v ∣ q ^ 1 := pow_dvd_pow q (by omega)
      _ = q := pow_one q
  · exfalso
    apply hsq
    exact (pow_dvd_pow q hv2).trans (hv ▸ Nat.gcd_dvd_left M c.natAbs)

/-- **Prime-power support theorem** for `M = Σ_{j<q} (2^K)^(j q^(r-1)) (3^p)^((q-1-j) q^(r-1))`. -/
theorem prime_power_support (q r K p : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q →
      ℓ ∣ ∑ j ∈ Finset.range q, (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) →
      q ^ r ∣ ℓ - 1) ∧
    ¬ q ^ 2 ∣ ∑ j ∈ Finset.range q,
      (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) ∧
    (∀ c : ℤ, c ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ c.natAbs → ℓ < q ^ r) →
      Nat.gcd (∑ j ∈ Finset.range q,
        (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs ∣ q) := by
  rw [M_eq]
  have h1 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q →
      ℓ ∣ ∑ j ∈ Finset.range q,
        ((2 ^ K) ^ q ^ (r - 1)) ^ j * ((3 ^ p) ^ q ^ (r - 1)) ^ (q - 1 - j) →
      q ^ r ∣ ℓ - 1 := fun ℓ hℓ hne h => support q r K p ℓ hq hr hℓ hne h
  have h2 := not_sq_dvd q r K p hq hK
  exact ⟨h1, h2, fun c hc hsmall => gcd_dvd q r _ h1 h2 c hc hsmall⟩

/-- The exceptional prime divides `M` only if it divides `D - A`. -/
theorem dvd_delta (q r K p : ℕ) (hq : q.Prime)
    (h1 : q ∣ ∑ j ∈ Finset.range q,
      ((2 ^ K) ^ q ^ (r - 1)) ^ j * ((3 ^ p) ^ q ^ (r - 1)) ^ (q - 1 - j)) :
    (q : ℤ) ∣ 2 ^ K - 3 ^ p := by
  haveI := Fact.mk hq
  have hm : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ hq.pos
  obtain ⟨-, hA⟩ := units_of_dvd q q _ K p hq hq.one_lt.le hm h1
  have hM := (natCast_zero_iff _ q).mpr h1
  push_cast at hM
  rw [ZMod.pow_card_pow, ZMod.pow_card_pow, hom_sum _ _ hA] at hM
  have hsum := (mul_eq_zero.mp hM).resolve_left (pow_ne_zero _ hA)
  have hx1 : (2 : ZMod q) ^ K * ((3 : ZMod q) ^ p)⁻¹ = 1 := by
    by_contra hx
    have := geom_sum_mul ((2 : ZMod q) ^ K * ((3 : ZMod q) ^ p)⁻¹) q
    rw [hsum, zero_mul, ZMod.pow_card] at this
    exact hx (sub_eq_zero.mp this.symm)
  rw [mul_inv_eq_one₀ hA] at hx1
  rw [← CharP.intCast_eq_zero_iff (ZMod q) q]
  push_cast
  rw [hx1, sub_self]

/-- **Gcd corollary.** If every prime factor of `c ≠ 0` is `< q^r`, `1 < D - A`, and the edge
case `q = D - A`, `q ∣ c` is excluded, then `gcd(M, |c|) < D - A`.  (The gcd is `1` or `q`, and it
is `q` only if `q ∣ c` and `q ∣ D - A`.) -/
theorem gcd_lt (q r K p : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hK : 1 ≤ K) (c : ℤ) (hc : c ≠ 0)
    (hsmall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ c.natAbs → ℓ < q ^ r)
    (hδ : 1 < (2 : ℤ) ^ K - 3 ^ p)
    (hedge : (q : ℤ) ≠ 2 ^ K - 3 ^ p ∨ ¬ (q : ℤ) ∣ c) :
    (Nat.gcd (∑ j ∈ Finset.range q,
        (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs : ℤ) <
      2 ^ K - 3 ^ p := by
  have h := ((prime_power_support q r K p hq hr hK).2.2 c hc hsmall)
  rcases (Nat.dvd_prime hq).mp h with h1 | hgq
  · rw [h1]
    exact_mod_cast hδ
  · have hqM := hgq ▸ Nat.gcd_dvd_left (∑ j ∈ Finset.range q,
      (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs
    have hqc := hgq ▸ Nat.gcd_dvd_right (∑ j ∈ Finset.range q,
      (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs
    rw [M_eq] at hqM
    have hqΔ := dvd_delta q r K p hq hqM
    have hle := Int.le_of_dvd (by linarith) hqΔ
    rw [hgq]
    rcases hedge with hne | hndvd
    · exact lt_of_le_of_ne hle hne
    · exact absurd (Int.ofNat_dvd_left.mpr hqc) hndvd

end FrozenGapPrimePowerSupport

namespace FrozenGapAlignedPrimePower

open BalancedFrozenGap

/-! ## Integer data of the composite -/

/-- Slope numerator of a letter. -/
def slope (b : Bool) : ℤ := if b then 59049 else 2187

/-- Intercept numerator of a letter. -/
def icpt (b : Bool) : ℤ := if b then 5103 else 189

/-- Denominator of a letter. -/
def denom (b : Bool) : ℤ := if b then 65536 else 2048

/-- Slope numerator `A` of the composite of a word. -/
def cA : List Bool → ℤ
  | [] => 1
  | b :: w => cA w * slope b

/-- Denominator `D` of the composite of a word. -/
def cD : List Bool → ℤ
  | [] => 1
  | b :: w => cD w * denom b

/-- Intercept numerator `B` of the composite of a word. -/
def cB : List Bool → ℤ
  | [] => 0
  | b :: w => cA w * icpt b + cB w * denom b

/-- Exponent of `3` in `A`. -/
def pe : List Bool → ℕ
  | [] => 0
  | b :: w => pe w + if b then 10 else 7

/-- Exponent of `2` in `D`. -/
def ke : List Bool → ℕ
  | [] => 0
  | b :: w => ke w + if b then 16 else 11

theorem cA_eq (w : List Bool) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons b w ih => cases b <;> simp [cA, pe, ih, slope, pow_add]

theorem cD_eq (w : List Bool) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons b w ih => cases b <;> simp [cD, ke, ih, denom, pow_add]

theorem pe_eq_count (w : List Bool) : pe w = 7 * w.count false + 10 * w.count true := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_count (w : List Bool) : ke w = 11 * w.count false + 16 * w.count true := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

theorem cD_pos (w : List Bool) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a word is `x ↦ (A x + B) / D`. -/
theorem wordMap_eq (w : List Bool) (x : ℚ) :
    wordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [wordMap, cA, cB, cD]
  | cons b w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    cases b <;>
    · simp only [wordMap, ih, letterMap, cA, cB, cD, slope, icpt, denom]
      push_cast
      field_simp
      ring

theorem wordMap_single_one (x : ℚ) : wordMap [false] x = (2187 * x + 189) / 2048 := rfl

theorem wordMap_single_two (x : ℚ) : wordMap [true] x = (59049 * x + 5103) / 65536 := rfl

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

/-- An example: the mechanical word of slope `2/5` and intercept `0` is `11212`. -/
theorem mech_example : mech 2 5 0 = [false, false, true, false, true] := by decide

/-- The closing condition `D - A ∣ B`. -/
def Closes (w : List Bool) : Prop := cD w - cA w ∣ cB w

/-- An integer fixed point of the composite is the same as `D - A ∣ B`. -/
theorem exists_int_fixed_iff (w : List Bool) :
    (∃ x : ℤ, wordMap w (x : ℚ) = x) ↔ Closes w := by
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  constructor
  · rintro ⟨x, hx⟩
    rw [wordMap_eq, div_eq_iff hD] at hx
    have hx' : cA w * x + cB w = x * cD w := by exact_mod_cast hx
    exact ⟨x, by linear_combination hx'⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [wordMap_eq, div_eq_iff hD]
    have : cA w * x + cB w = x * cD w := by rw [hx]; ring
    exact_mod_cast this

/-! ## Algebra of composites -/

theorem cA_append (u v : List Bool) : cA (u ++ v) = cA u * cA v := by
  induction u with
  | nil => simp [cA]
  | cons b u ih => simp only [List.cons_append, cA, ih]; ring

theorem cD_append (u v : List Bool) : cD (u ++ v) = cD u * cD v := by
  induction u with
  | nil => simp [cD]
  | cons b u ih => simp only [List.cons_append, cD, ih]; ring

theorem cB_append (u v : List Bool) : cB (u ++ v) = cA v * cB u + cD u * cB v := by
  induction u with
  | nil => simp [cB, cD]
  | cons b u ih => simp only [List.cons_append, cB, cA_append, cD, ih]; ring

theorem pe_ge {w : List Bool} (hw : w ≠ []) : 7 ≤ pe w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [pe]

theorem ke_ge {w : List Bool} (hw : w ≠ []) : 11 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [ke]

theorem isCoprime_add_mul {x y : ℤ} (h : IsCoprime x y) (z : ℤ) : IsCoprime (x + y * z) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * z, by linear_combination huv⟩

/-- The defect `D - A` of a nonempty word is coprime to every power of `2` and of `3`. -/
theorem delta_coprime {w : List Bool} (hw : w ≠ []) (m : ℕ) :
    IsCoprime (cD w - cA w) (2 ^ m) ∧ IsCoprime (cD w - cA w) (3 ^ m) := by
  rw [cA_eq, cD_eq]
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨K, hK⟩ : ∃ K, ke w = K + 1 := ⟨ke w - 1, by have := ke_ge hw; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, pe w = p + 1 := ⟨pe w - 1, by have := pe_ge hw; omega⟩
  rw [hK, hp]
  constructor
  · have h1 : IsCoprime (-(3 : ℤ) ^ (p + 1)) 2 := (h23.symm.pow_left).neg_left
    have h2 := isCoprime_add_mul h1 (2 ^ K)
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = -(3 : ℤ) ^ (p + 1) + 2 * 2 ^ K := by ring
    rw [e]
    exact h2.pow_right
  · have h1 : IsCoprime ((2 : ℤ) ^ (K + 1)) 3 := h23.pow_left
    have h2 := isCoprime_add_mul h1 (-(3 ^ p))
    have e : (2 : ℤ) ^ (K + 1) - 3 ^ (p + 1) = 2 ^ (K + 1) + 3 * -(3 ^ p) := by ring
    rw [e]
    exact h2.pow_right

theorem delta_ne_zero {w : List Bool} (hw : w ≠ []) : cD w - cA w ≠ 0 := by
  intro h
  have := (delta_coprime hw 1).1
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at this
  norm_num at this

/-- Closing is invariant under rotation. -/
theorem closes_comm {u v : List Bool} (h : Closes (u ++ v)) : Closes (v ++ u) := by
  by_cases hv : v = []
  · subst hv; simpa using h
  have hne : u ++ v ≠ [] := by simp [hv]
  have hc := (delta_coprime hne (pe v)).2
  rw [← cA_eq] at hc
  unfold Closes at *
  have hΔ : cD (v ++ u) - cA (v ++ u) = cD (u ++ v) - cA (u ++ v) := by
    simp only [cA_append, cD_append]; ring
  rw [hΔ]
  apply hc.dvd_of_dvd_mul_left
  have key : cA v * cB (v ++ u) =
      cD v * cB (u ++ v) - (cD (u ++ v) - cA (u ++ v)) * cB v := by
    simp only [cA_append, cD_append, cB_append]; ring
  rw [key]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

/-! ## Weighted sums -/

theorem sum_succ (x y : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j * f j =
      x ^ n * f 0 + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

theorem S_succ (x y : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), x ^ (n + 1 - 1 - j) * y ^ j =
      x ^ n + y * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ]
    ring

/-- `(y - x) Σ_{j<n} x^(n-1-j) y^j = y^n - x^n`. -/
theorem geom (x y : ℤ) (n : ℕ) :
    (y - x) * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j = y ^ n - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    linear_combination y * ih

/-- A vanishing weighted sum with small digits has zero digits. -/
theorem digits_zero (x y : ℤ) (hcop : IsCoprime y x) :
    ∀ (n : ℕ) (e : ℕ → ℤ), (∀ j, j < n → |e j| < y) →
      ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e j = 0 → ∀ j, j < n → e j = 0 := by
  intro n
  induction n with
  | zero => intro e _ _ j hj; omega
  | succ n ih =>
    intro e he hsum j hj
    rw [sum_succ] at hsum
    have hy : 0 < y := lt_of_le_of_lt (abs_nonneg _) (he 0 (by omega))
    have h0 : y ∣ x ^ n * e 0 :=
      ⟨-∑ j ∈ Finset.range n, x ^ (n - 1 - j) * y ^ j * e (j + 1), by linarith⟩
    have e0 : e 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcop.pow_right.dvd_of_dvd_mul_left h0) (he 0 (by omega))
    rw [e0, mul_zero, zero_add] at hsum
    have hrest := (mul_eq_zero.mp hsum).resolve_left hy.ne'
    have := ih (fun j => e (j + 1)) (fun j hj => he (j + 1) (by omega)) hrest
    cases j with
    | zero => exact e0
    | succ j => exact this j (by omega)

/-- Splitting a weighted sum of length `q m` into `q` blocks of length `m`. -/
theorem block_sum (A D : ℤ) (m : ℕ) :
    ∀ (q : ℕ) (f : ℕ → ℤ), ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f i =
      ∑ j ∈ Finset.range q, (A ^ m) ^ (q - 1 - j) * (D ^ m) ^ j *
        ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := by
  intro q
  induction q with
  | zero => intro f; simp
  | succ q ih =>
    intro f
    rw [show (q + 1) * m = m + q * m by ring, Finset.sum_range_add, sum_succ (A ^ m) (D ^ m)]
    have h1 : ∑ x ∈ Finset.range m, A ^ (m + q * m - 1 - x) * D ^ x * f x =
        (A ^ m) ^ q * ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (0 * m + t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [show m + q * m - 1 - t = q * m + (m - 1 - t) by omega, pow_add, ← pow_mul,
        zero_mul, zero_add, mul_comm m q]
      ring
    have h2 : ∑ x ∈ Finset.range (q * m), A ^ (m + q * m - 1 - (m + x)) * D ^ (m + x) * f (m + x) =
        D ^ m * ∑ i ∈ Finset.range (q * m), A ^ (q * m - 1 - i) * D ^ i * f (m + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show m + q * m - 1 - (m + i) = q * m - 1 - i by omega, pow_add]
      ring
    rw [h1, h2, ih (fun i => f (m + i))]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show m + (j * m + t) = (j + 1) * m + t by ring]

/-! ## The abstract theorem -/

/-- **Block-period obstruction.** If `Φ ∣ c T` and `gcd(Φ, c) < D - A`, the mask `v` has
period `m` on `[0, q m)`. -/
theorem block_period_of_dvd (A D c : ℤ) (q m : ℕ) (v : ℕ → Bool) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hq : 2 ≤ q) (hm : 0 < m)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) c : ℤ) < D - A)
    (hdiv : (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) ∣
      c * ∑ i ∈ Finset.range (q * m), (if v i then A ^ (q * m - 1 - i) * D ^ i else 0)) :
    ∀ i, i + m < q * m → v i = v (i + m) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hD : 0 < D := by linarith
  have hδ : 0 < D - A := by linarith
  -- letters as integers
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ i, f i = if v i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hf01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun i => by rw [hf]; split_ifs <;> norm_num
  -- block values
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = A ^ m := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = D ^ m := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℤ, Sm = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ,
      ∀ j, F j = ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * f (j * m + t) := ⟨_, fun _ => rfl⟩
  have hFb : ∀ j, 0 ≤ F j ∧ F j ≤ Sm := by
    intro j
    rw [hF, hSm]
    constructor
    · exact Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hf01 _).1)
    · apply Finset.sum_le_sum
      intro t _
      have := (hf01 (j * m + t)).2
      have h0 : 0 ≤ A ^ (m - 1 - t) * D ^ t := by positivity
      nlinarith
  have hgeomm : (D - A) * Sm = d - a := by rw [hSm, ha, hd]; exact geom A D m
  have hSm0 : 0 ≤ Sm := by rw [hSm]; exact Finset.sum_nonneg (fun t _ => by positivity)
  have ha0 : 0 < a := by rw [ha]; positivity
  have had : a < d := by rw [ha, hd]; exact pow_lt_pow_left₀ hAD hA.le hm.ne'
  have hda : IsCoprime d a := by rw [ha, hd]; exact hcop.symm.pow
  have hd0 : 0 < d := by linarith
  have hw : ∀ i j : ℕ, 0 ≤ a ^ i * d ^ j := fun i j =>
    mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hd0.le _)
  -- the mask sum in blocks
  have hT : ∑ i ∈ Finset.range ((q' + 1) * m), (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0)
      = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j := by
    have e1 : ∑ i ∈ Finset.range ((q' + 1) * m),
        (if v i then A ^ ((q' + 1) * m - 1 - i) * D ^ i else 0) =
        ∑ i ∈ Finset.range ((q' + 1) * m), A ^ ((q' + 1) * m - 1 - i) * D ^ i * f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf]
      split_ifs <;> ring
    rw [e1, block_sum A D m (q' + 1) f]
    apply Finset.sum_congr rfl
    intro j _
    rw [hF j, ha, hd]
  have hΦ : ∑ j ∈ Finset.range (q' + 1), A ^ ((q' + 1 - 1 - j) * m) * D ^ (j * m) =
      ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ha, hd, ← pow_mul, ← pow_mul, mul_comm m, mul_comm m]
  rw [hT, hΦ] at hdiv
  rw [hΦ] at hsmall
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℤ, Φ = ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j := ⟨_, rfl⟩
  have hΦR : Φ = d ^ q' + a * R := by
    rw [hΦdef, hR, Finset.sum_range_succ, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
  have hR0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg (fun j _ => hw _ _)
  have hgeomq : (d - a) * R = d ^ q' - a ^ q' := by rw [hR]; exact geom a d q'
  rw [← hΦdef] at hdiv hsmall
  -- the remainder `H`
  obtain ⟨H, hH⟩ : ∃ H : ℤ, H = ∑ j ∈ Finset.range q', a ^ (q' - 1 - j) * d ^ j * (F j - F q') :=
    ⟨_, rfl⟩
  have hTdec : ∑ j ∈ Finset.range (q' + 1), a ^ (q' + 1 - 1 - j) * d ^ j * F j =
      F q' * Φ + a * H := by
    have key : ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j * F j =
        F q' * ∑ j ∈ Finset.range q', a ^ (q' + 1 - 1 - j) * d ^ j + a * H := by
      rw [hH, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show q' + 1 - 1 - j = (q' - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hΦdef, Finset.sum_range_succ, Finset.sum_range_succ, key]
    ring
  rw [hTdec] at hdiv
  -- `Φ` is coprime to `a`, so `Φ ∣ c H`
  have hΦa : IsCoprime Φ a := by
    obtain ⟨u, w, huw⟩ := hda.pow_left (m := q')
    refine ⟨u, w - u * R, ?_⟩
    rw [hΦR]
    linear_combination huw
  have hΦcH : Φ ∣ c * H := by
    have h1 : Φ ∣ a * (c * H) := by
      have h2 : Φ ∣ c * (F q' * Φ + a * H) - c * F q' * Φ := dvd_sub hdiv (dvd_mul_left _ _)
      rw [show c * (F q' * Φ + a * H) - c * F q' * Φ = a * (c * H) by ring] at h2
      exact h2
    exact hΦa.dvd_of_dvd_mul_left h1
  -- size of `H`
  have hdq : d ^ q' ≤ Φ := by
    rw [hΦR]
    have : 0 ≤ a * R := mul_nonneg ha0.le hR0
    linarith
  have hHabs : (D - A) * |H| ≤ d ^ q' - a ^ q' := by
    have h1 : |H| ≤ Sm * R := by
      rw [hH, hR, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, abs_of_nonneg (hw (q' - 1 - j) j)]
      have hG : |F j - F q'| ≤ Sm := by
        rw [abs_le]
        constructor <;> linarith [hFb j, hFb q']
      have h0 := hw (q' - 1 - j) j
      nlinarith
    calc (D - A) * |H| ≤ (D - A) * (Sm * R) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = (d - a) * R := by rw [← hgeomm]; ring
      _ = d ^ q' - a ^ q' := hgeomq
  have hH0 : H = 0 := by
    by_contra hne
    have hΦpos : 0 < Φ := lt_of_lt_of_le (pow_pos hd0 _) hdq
    -- `Φ ∣ gcd(Φ, c) · |H|`
    have hdvd : Φ.natAbs ∣ Int.gcd Φ c * H.natAbs := by
      have h1 : ((Φ.natAbs : ℕ) : ℤ) ∣ c * H := Int.natAbs_dvd.mpr hΦcH
      have h2 : ((Φ.natAbs : ℕ) : ℤ) ∣ Φ * H := Int.natAbs_dvd.mpr (dvd_mul_right _ _)
      have h3 := Int.dvd_gcd h1 h2
      rw [Int.gcd_mul_right, Int.gcd_comm] at h3
      exact h3
    have hle : Φ.natAbs ≤ Int.gcd Φ c * H.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (Int.gcd_pos_of_ne_zero_left _ hΦpos.ne') (Int.natAbs_pos.mpr hne))
        hdvd
    have hleZ : Φ ≤ (Int.gcd Φ c : ℤ) * |H| := by
      have := (Nat.cast_le (α := ℤ)).mpr hle
      push_cast [Int.natCast_natAbs, abs_of_pos hΦpos] at this
      exact this
    have hHpos : 0 < |H| := abs_pos.mpr hne
    have : (Int.gcd Φ c : ℤ) * |H| < (D - A) * |H| := mul_lt_mul_of_pos_right hsmall hHpos
    have : 0 ≤ a ^ q' := pow_nonneg ha0.le _
    linarith
  -- block values agree
  have hSmd : Sm < d := by nlinarith
  have hG : ∀ j, j < q' → F j - F q' = 0 := by
    apply digits_zero a d hda q' (fun j => F j - F q')
    · intro j _
      rw [abs_lt]
      constructor <;> linarith [hFb j, hFb q']
    · rw [← hH, hH0]
  -- letters agree
  have hlet : ∀ j, j < q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj
    have h1 : ∑ t ∈ Finset.range m, A ^ (m - 1 - t) * D ^ t * (f (j * m + t) - f (q' * m + t)) = 0 := by
      have := hG j hj
      rw [hF, hF, ← Finset.sum_sub_distrib] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hDA : IsCoprime D A := hcop.symm
    have h2 := digits_zero A D hDA m (fun t => f (j * m + t) - f (q' * m + t))
      (fun t _ => by
        rw [abs_lt]
        constructor <;> linarith [hf01 (j * m + t), hf01 (q' * m + t)]) h1
    intro t ht
    have := h2 t ht
    linarith
  have hlet' : ∀ j, j ≤ q' → ∀ t, t < m → f (j * m + t) = f (q' * m + t) := by
    intro j hj t ht
    rcases Nat.lt_or_ge j q' with h | h
    · exact hlet j h t ht
    · rw [show j = q' by omega]
  intro i hi
  have hfi : f i = f (i + m) := by
    obtain ⟨j, t, hjt, htm⟩ : ∃ j t, i = j * m + t ∧ t < m :=
      ⟨i / m, i % m, by rw [mul_comm]; exact (Nat.div_add_mod i m).symm, Nat.mod_lt _ hm⟩
    have hj : j < q' := by
      have : j * m < q' * m := by
        have : (q' + 1) * m = q' * m + m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    rw [hjt, show j * m + t + m = (j + 1) * m + t by ring, hlet' j hj.le t htm,
      hlet' (j + 1) hj t htm]
  rw [hf, hf] at hfi
  revert hfi
  cases v i <;> cases v (i + m) <;> decide


/-! ## Words made of blocks -/

/-- The weighted numerator `Hsum [c₀, …, c_{k-1}] = Σ_j A^(k-1-j) D^j c_j`, by recursion. -/
def Hsum (A D : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => A ^ xs.length * x + D * Hsum A D xs

theorem Hsum_map_range (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    Hsum A D ((List.range k).map f) = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f j := by
  induction k generalizing f with
  | zero => simp [Hsum]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Hsum, List.length_map,
      List.length_range, ih, sum_succ]
    rfl

theorem ofFn_eq_map_range {α : Type} (g : ℕ → α) :
    ∀ n, List.ofFn (fun i : Fin n => g i.val) = (List.range n).map g := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact ih (fun i => g (i + 1))

/-- Slope, denominator and intercept of a concatenation of blocks with a common slope and
denominator. -/
theorem flatten_data (A₀ D₀ : ℤ) :
    ∀ L : List (List Bool), (∀ x ∈ L, cA x = A₀ ∧ cD x = D₀) →
      cA L.flatten = A₀ ^ L.length ∧ cD L.flatten = D₀ ^ L.length ∧
        cB L.flatten = Hsum A₀ D₀ (L.map cB) := by
  intro L
  induction L with
  | nil => intro _; simp [cA, cD, cB, Hsum]
  | cons x L ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatten_cons, cA_append, h1, hx1, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cD_append, h2, hx2, List.length_cons, pow_succ']
    · rw [List.flatten_cons, cB_append, h1, h3, hx2, List.map_cons, Hsum, List.length_map]

/-- `2^K F_w(0)` is the integer intercept `B_w` when `D_w = 2^K`. -/
theorem num_intercept (w : List Bool) (K : ℕ) (hk : ke w = K) :
    ((2 : ℚ) ^ K * wordMap w 0).num = cB w := by
  have hD : (cD w : ℚ) = 2 ^ K := by rw [cD_eq, hk]; push_cast; rfl
  have hD0 : ((2 : ℚ) ^ K) ≠ 0 := by positivity
  rw [wordMap_eq, hD, mul_zero, zero_add, mul_div_cancel₀ _ hD0]
  exact Rat.num_intCast _

/-! ## Main theorem -/

/-- **Aligned two-block words.** Let `X`, `Y` have the same letter counts, slope `A = 3^p` and
denominator `D = 2^K` with `A < D`, and intercepts `B_X`, `B_Y`. If the word obtained from a mask
`v` of length `q m` (`true ↦ Y`, `false ↦ X`) has an integer fixed point and
`gcd(Φ, B_Y - B_X) < D - A` with `Φ = Σ_{j<q} A^((q-1-j) m) D^(j m)`, then `v` has period `m`. -/
theorem aligned_blocks_period (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (v : ℕ → Bool)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q,
        ((3 : ℤ) ^ (7 * X.count false + 10 * X.count true)) ^ ((q - 1 - j) * m) *
          ((2 : ℤ) ^ (11 * X.count false + 16 * X.count true)) ^ (j * m))
        ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num) : ℤ) <
      (2 : ℤ) ^ (11 * X.count false + 16 * X.count true) -
        (3 : ℤ) ^ (7 * X.count false + 10 * X.count true))
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * m) => if v i.val then Y else X)).flatten
      (z : ℚ) = z) :
    ∀ i, i + m < q * m → v i = v (i + m) := by
  obtain ⟨p, hp⟩ : ∃ p, 7 * X.count false + 10 * X.count true = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, 11 * X.count false + 16 * X.count true = K := ⟨_, rfl⟩
  have hpX : pe X = p := by rw [pe_eq_count, hp]
  have hpY : pe Y = p := by rw [pe_eq_count, ← hF, ← hT, hp]
  have hkX : ke X = K := by rw [ke_eq_count, hK]
  have hkY : ke Y = K := by rw [ke_eq_count, ← hF, ← hT, hK]
  have hKY : 11 * Y.count false + 16 * Y.count true = K := by rw [← hF, ← hT, hK]
  rw [hp, hK] at hstrict
  rw [hp, hK, hKY, num_intercept X K hkX, num_intercept Y K hkY] at hsmall
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ, A₀ = 3 ^ p := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℤ, D₀ = 2 ^ K := ⟨_, rfl⟩
  rw [← hA₀, ← hD₀] at hsmall
  have hAX : cA X = A₀ := by rw [cA_eq, hpX, hA₀]
  have hAY : cA Y = A₀ := by rw [cA_eq, hpY, hA₀]
  have hDX : cD X = D₀ := by rw [cD_eq, hkX, hD₀]
  have hDY : cD Y = D₀ := by rw [cD_eq, hkY, hD₀]
  have hApos : 0 < A₀ := by rw [hA₀]; positivity
  have hAD : A₀ < D₀ := by rw [hA₀, hD₀]; exact_mod_cast hstrict
  have hcop : IsCoprime A₀ D₀ := by
    rw [hA₀, hD₀]
    exact (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  -- the expanded word
  obtain ⟨blk, hblk⟩ : ∃ blk : ℕ → List Bool, ∀ i, blk i = if v i then Y else X :=
    ⟨_, fun _ => rfl⟩
  rw [show (fun i : Fin (q * m) => if v i.val then Y else X) = (fun i : Fin (q * m) => blk i.val)
    from funext fun i => (hblk i).symm, ofFn_eq_map_range blk (q * m),
    exists_int_fixed_iff] at hfix
  have hL : ∀ x ∈ (List.range (q * m)).map blk, cA x = A₀ ∧ cD x = D₀ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [hblk]
    split_ifs
    · exact ⟨hAY, hDY⟩
    · exact ⟨hAX, hDX⟩
  obtain ⟨h1, h2, h3⟩ := flatten_data A₀ D₀ _ hL
  unfold Closes at hfix
  rw [h1, h2, h3, List.length_map, List.length_range, List.map_map, Hsum_map_range] at hfix
  -- `B = B_X S + c T`
  obtain ⟨Sk, hSk⟩ : ∃ Sk : ℤ, Sk = ∑ i ∈ Finset.range (q * m), A₀ ^ (q * m - 1 - i) * D₀ ^ i :=
    ⟨_, rfl⟩
  have hBsplit : ∑ i ∈ Finset.range (q * m), A₀ ^ (q * m - 1 - i) * D₀ ^ i * (cB ∘ blk) i =
      cB X * Sk + (cB Y - cB X) *
        ∑ i ∈ Finset.range (q * m), (if v i then A₀ ^ (q * m - 1 - i) * D₀ ^ i else 0) := by
    rw [hSk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, hblk]
    split_ifs <;> ring
  have hgeomk : D₀ ^ (q * m) - A₀ ^ (q * m) = (D₀ - A₀) * Sk := by rw [hSk, geom]
  rw [hBsplit, hgeomk] at hfix
  have hST : Sk ∣ (cB Y - cB X) *
      ∑ i ∈ Finset.range (q * m), (if v i then A₀ ^ (q * m - 1 - i) * D₀ ^ i else 0) :=
    (dvd_add_right (dvd_mul_left Sk (cB X))).mp ((dvd_mul_left _ _).trans hfix)
  -- `Φ ∣ S_k`
  have hΦS : (∑ j ∈ Finset.range q, A₀ ^ ((q - 1 - j) * m) * D₀ ^ (j * m)) ∣ Sk := by
    have hb := block_sum A₀ D₀ m q (fun _ => 1)
    simp only [mul_one] at hb
    rw [hSk, hb, ← Finset.sum_mul]
    apply dvd_mul_of_dvd_left
    apply dvd_of_eq
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul, ← pow_mul, mul_comm m, mul_comm m]
  exact block_period_of_dvd A₀ D₀ (cB Y - cB X) q m v hApos hAD hcop hq hm
    hsmall (hΦS.trans hST)


/-! ## Unconditional prime-power exclusion -/

theorem pow3_mod8 (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- For frozen-gap clocks with `3^p < 2^K` and `K ≥ 3`, `D - A ≥ 2` (indeed `3^p + 1 ≢ 0 mod 8`). -/
theorem delta_gt_one (K p : ℕ) (hK : 3 ≤ K) (h : 3 ^ p < 2 ^ K) : 1 < (2 : ℤ) ^ K - 3 ^ p := by
  have h8 : 8 ∣ 2 ^ K := by
    have := pow_dvd_pow 2 hK
    norm_num at this
    exact this
  have hne : 2 ^ K ≠ 3 ^ p + 1 := by
    intro he
    rw [he] at h8
    rcases pow3_mod8 p with h1 | h1 <;> omega
  have : 3 ^ p + 1 < 2 ^ K := by omega
  have : ((3 ^ p + 1 : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at this
  linarith

/-- **Aligned masks of prime-power length.** Let `X`, `Y` have the same letter counts with
`A = 3^p < D = 2^K`, and let `c = B_Y - B_X` be the intercept difference. For a prime `q` and
`r ≥ 1` with every prime factor of `|c|` below `q^r`, and outside the edge case `q = D - A`,
`q ∣ c`: if the word of `q^r` blocks given by a mask `v` (`true ↦ Y`, `false ↦ X`) has an integer
fixed point, then `v` has period `q^(r-1)`. -/
theorem aligned_blocks_prime_power (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q r : ℕ) (hq : q.Prime) (hr : 1 ≤ r)
    (hsmall : ∀ ℓ : ℕ, ℓ.Prime →
      ℓ ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num).natAbs →
      ℓ < q ^ r)
    (hedge : (q : ℤ) ≠ 2 ^ (11 * X.count false + 16 * X.count true) -
        3 ^ (7 * X.count false + 10 * X.count true) ∨
      ¬ (q : ℤ) ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num))
    (v : ℕ → Bool)
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * q ^ (r - 1)) =>
      if v i.val then Y else X)).flatten (z : ℚ) = z) :
    ∀ i, i + q ^ (r - 1) < q * q ^ (r - 1) → v i = v (i + q ^ (r - 1)) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ,
      c = (((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
        (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num := ⟨_, rfl⟩
  rw [← hcdef] at hsmall hedge
  obtain ⟨p, hp⟩ : ∃ p, 7 * X.count false + 10 * X.count true = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, 11 * X.count false + 16 * X.count true = K := ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    intro h0
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := Nat.exists_infinite_primes (q ^ r)
    have := hsmall ℓ hℓ2 (by rw [h0]; simp)
    omega
  have hK3 : 3 ≤ K := by
    by_contra hlt
    have h0 : X.count false = 0 ∧ X.count true = 0 := by omega
    rw [h0.1, h0.2] at hstrict
    norm_num at hstrict
  rw [hp, hK] at hstrict hedge
  have hδ := delta_gt_one K p hK3 hstrict
  have hg := FrozenGapPrimePowerSupport.gcd_lt q r K p hq hr (by omega) c hc hsmall hδ hedge
  apply aligned_blocks_period X Y hF hT (by rw [hp, hK]; exact hstrict) q (q ^ (r - 1))
    hq.two_le (pow_pos hq.pos _) v _ hfix
  rw [← hcdef, hp, hK]
  have hΦ : (∑ j ∈ Finset.range q, ((3 : ℤ) ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) *
      ((2 : ℤ) ^ K) ^ (j * q ^ (r - 1))) =
      ((∑ j ∈ Finset.range q,
        (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) : ℕ) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hΦ]
  exact hg

/-- Every prime factor of `1935360 = 2^11 · 3^3 · 5 · 7` is below `8`. -/
theorem small_primes (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 1935360) : ℓ < 8 := by
  rw [show (1935360 : ℕ) = 2 ^ 11 * 3 ^ 3 * 5 * 7 by norm_num] at h
  rcases hℓ.dvd_mul.mp h with h | h
  · rcases hℓ.dvd_mul.mp h with h | h
    · rcases hℓ.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) (hℓ.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by norm_num) (hℓ.dvd_of_dvd_pow h)
        omega
    · have := Nat.le_of_dvd (by norm_num) h
      omega
  · have := Nat.le_of_dvd (by norm_num) h
    omega

/-- Non-vacuity and a genuine exclusion: for `X = 12`, `Y = 21` (`c = 1935360`, largest prime
factor `7`), `q = 2`, `r = 3`, the eight-block word with mask `10000000` (not `4`-periodic) has
no integer fixed point. -/
theorem aligned_prime_power_example :
    ¬ ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (2 * 2 ^ (3 - 1)) =>
      if (fun i => decide (i = 0) : ℕ → Bool) i.val then [true, false] else [false, true])).flatten
      (z : ℚ) = z := by
  intro hfix
  have cF : [false, true].count false = 1 := by simp
  have cT : [false, true].count true = 1 := by simp
  have dF : [true, false].count false = 1 := by simp
  have dT : [true, false].count true = 1 := by simp
  have hc : (((2 : ℚ) ^ (11 * [true, false].count false + 16 * [true, false].count true)) *
        wordMap [true, false] 0).num -
      (((2 : ℚ) ^ (11 * [false, true].count false + 16 * [false, true].count true)) *
        wordMap [false, true] 0).num = 1935360 := by
    rw [cF, cT, dF, dT, num_intercept [true, false] 27 (by rfl),
      num_intercept [false, true] 27 (by rfl)]
    norm_num [cB, cA, slope, icpt, denom]
  have h := aligned_blocks_prime_power [false, true] [true, false] (by simp) (by simp)
    (by rw [cF, cT]; norm_num) 2 3 Nat.prime_two (by norm_num)
    (by rw [hc]; exact fun ℓ hℓ hd => small_primes ℓ hℓ hd)
    (Or.inl (by rw [cF, cT]; norm_num)) (fun i => decide (i = 0)) hfix 0 (by norm_num)
  exact absurd h (by decide)

end FrozenGapAlignedPrimePower

open BalancedFrozenGap in
theorem solution (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q r : ℕ) (hq : q.Prime) (hr : 1 ≤ r)
    (hsmall : ∀ ℓ : ℕ, ℓ.Prime →
      ℓ ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num).natAbs →
      ℓ < q ^ r)
    (hedge : (q : ℤ) ≠ 2 ^ (11 * X.count false + 16 * X.count true) -
        3 ^ (7 * X.count false + 10 * X.count true) ∨
      ¬ (q : ℤ) ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num))
    (v : ℕ → Bool)
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * q ^ (r - 1)) =>
      if v i.val then Y else X)).flatten (z : ℚ) = z) :
    ∀ i, i + q ^ (r - 1) < q * q ^ (r - 1) → v i = v (i + q ^ (r - 1)) :=
  FrozenGapAlignedPrimePower.aligned_blocks_prime_power X Y hF hT hstrict q r hq hr hsmall hedge v
    hfix
