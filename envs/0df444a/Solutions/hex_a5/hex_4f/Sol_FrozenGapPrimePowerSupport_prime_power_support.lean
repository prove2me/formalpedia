-- Prove2me | solution 1 for FrozenGapPrimePowerSupport.prime_power_support
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:29:07.676137+00:00
-- url     : https://prove2.me/submissions/2992a9bd-960e-456c-829a-e1648d754311

import Mathlib

/-!
# Prime-power support of `Φ_{q^r}(2^K, 3^p)`

Let `q` be prime, `r ≥ 1`, `m = q^(r-1)`, `D = 2^K` with `K ≥ 1`, `A = 3^p`, and
`M = Σ_{j<q} D^(j m) A^((q-1-j) m)` (the homogenized cyclotomic value `Φ_{q^r}(D, A)`).
Main result (`prime_power_support`):

1. every prime `ℓ ≠ q` dividing `M` satisfies `q^r ∣ ℓ - 1`;
2. `q^2 ∤ M`;
3. if `c ≠ 0` and every prime factor of `|c|` is `< q^r`, then `gcd(M, |c|) ∣ q`.

Proof.  (1) A prime `ℓ ∣ M` divides neither `D` nor `A` (otherwise `M` reduces to a single
nonzero power).  In `ZMod ℓ` put `x = D / A`, `y = x^m`; then `Σ_{j<q} y^j = 0`, so `y ≠ 1`
(else the sum is `q ≠ 0`) and `y^q = 1`.  Hence `orderOf x = q^r`, which divides `ℓ - 1`.
(2) If `q ∣ M` then `q ∤ D A`, so `q ≠ 2`; by Fermat `y = x`, and `Σ x^j = 0` forces `x = 1`, so
`D^m = A^m + q t`.  Modulo `q^2`, `M A^m ≡ q A^(m q) + q t A^(m(q-1)) Σ_{j<q} j ≡ q A^(m q)`
(as `q` is odd, `q ∣ Σ_{j<q} j`), which is not `0` modulo `q^2`.  (3) follows from (1), (2).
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

/-- Example: `q = 5`, `r = 1`, `D = 4`, `A = 9` (`D ≡ A mod 5`): `M = 11605 = 5 · 11 · 211`, with
the exceptional prime to the first power and `11 ≡ 211 ≡ 1 (mod 5)`. -/
example : ∑ j ∈ Finset.range 5, (2 ^ 2) ^ (j * 5 ^ (1 - 1)) * (3 ^ 2) ^ ((5 - 1 - j) * 5 ^ (1 - 1)) =
    5 * 11 * 211 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end FrozenGapPrimePowerSupport

theorem solution (q r K p : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q →
      ℓ ∣ ∑ j ∈ Finset.range q, (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) →
      q ^ r ∣ ℓ - 1) ∧
    ¬ q ^ 2 ∣ ∑ j ∈ Finset.range q,
      (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) ∧
    (∀ c : ℤ, c ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ c.natAbs → ℓ < q ^ r) →
      Nat.gcd (∑ j ∈ Finset.range q,
        (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs ∣ q) :=
  FrozenGapPrimePowerSupport.prime_power_support q r K p hq hr hK
