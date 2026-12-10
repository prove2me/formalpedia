-- Prove2me | solution 1 for generalized_fermat_equation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-10T12:54:59.014173+00:00
-- url     : https://prove2.me/submissions/db6805fe-4963-4cb4-b4a9-d834df3fbc24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_49.hex_b9.Thm_ABC_Conjecture__49b98b

open scoped BigOperators

noncomputable section

namespace GFE

private lemma rad_le_self (n : ℕ) (hn : 0 < n) : radicalDM n ≤ n := by
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
private lemma rad_three_le (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    radicalDM (a*b*c) ≤ a*b*c := rad_le_self (a*b*c) (mul_pos (mul_pos ha hb) hc)
private lemma rad_pow_eq (a b c p q r : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    radicalDM (a^p * b^q * c^r) = radicalDM (a*b*c) := by
  unfold radicalDM
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero p (ne_of_gt ha)) (pow_ne_zero q (ne_of_gt hb))) (pow_ne_zero r (ne_of_gt hc))]
  rw [Nat.primeFactors_mul (pow_ne_zero p (ne_of_gt ha)) (pow_ne_zero q (ne_of_gt hb))]
  rw [Nat.primeFactors_pow a hp, Nat.primeFactors_pow b hq, Nat.primeFactors_pow c hr]
  have hab := Nat.primeFactors_mul (ne_of_gt ha) (ne_of_gt hb)
  have habc := Nat.primeFactors_mul (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)) (ne_of_gt hc)
  rw [habc, hab]

private lemma abs_sum_case (x y z : ℤ) (h : x + y = z) :
    x.natAbs + y.natAbs = z.natAbs ∨
    x.natAbs + z.natAbs = y.natAbs ∨
    y.natAbs + z.natAbs = x.natAbs := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · left
      have ex : (x.natAbs : ℤ) = -x := by omega
      have ey : (y.natAbs : ℤ) = -y := by omega
      have ez : (z.natAbs : ℤ) = -z := by omega
      exact_mod_cast (show x.natAbs + y.natAbs = z.natAbs by omega)
    · subst y; simp at h; subst z; exact Or.inr (Or.inr (by simp))
    · by_cases hz0 : 0 ≤ z
      · right; left
        have ex : (x.natAbs : ℤ) = -x := by omega
        have ey : (y.natAbs : ℤ) = y := by omega
        have ez : (z.natAbs : ℤ) = z := by omega
        exact_mod_cast (show x.natAbs + z.natAbs = y.natAbs by omega)
      · right; right
        have hz : z < 0 := lt_of_not_ge hz0
        have ex : (x.natAbs : ℤ) = -x := by omega
        have ey : (y.natAbs : ℤ) = y := by omega
        have ez : (z.natAbs : ℤ) = -z := by omega
        exact_mod_cast (show y.natAbs + z.natAbs = x.natAbs by omega)
  · subst x; simp at h; subst z; exact Or.inr (Or.inl (by simp))
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · by_cases hz0 : 0 ≤ z
      · right; right
        have ex : (x.natAbs : ℤ) = x := by omega
        have ey : (y.natAbs : ℤ) = -y := by omega
        have ez : (z.natAbs : ℤ) = z := by omega
        exact_mod_cast (show y.natAbs + z.natAbs = x.natAbs by omega)
      · right; left
        have hz : z < 0 := lt_of_not_ge hz0
        have ex : (x.natAbs : ℤ) = x := by omega
        have ey : (y.natAbs : ℤ) = -y := by omega
        have ez : (z.natAbs : ℤ) = -z := by omega
        exact_mod_cast (show x.natAbs + z.natAbs = y.natAbs by omega)
    · subst y; simp at h; subst z; exact Or.inl (by simp)
    · left
      have ex : (x.natAbs : ℤ) = x := by omega
      have ey : (y.natAbs : ℤ) = y := by omega
      have ez : (z.natAbs : ℤ) = z := by omega
      exact_mod_cast (show x.natAbs + y.natAbs = z.natAbs by omega)

private lemma dvd_of_dvd_natAbs_pow (ℓ : ℕ) (a : ℤ) (p : ℕ)
    (h : ℓ ∣ (a ^ p).natAbs) : (ℓ : ℤ) ∣ a ^ p := Int.natAbs_dvd_natAbs.mp (by simpa using h)
private lemma natAbs_pow_dvd_of_dvd (ℓ : ℕ) (a : ℤ) (p : ℕ)
    (h : (ℓ : ℤ) ∣ a ^ p) : ℓ ∣ (a ^ p).natAbs := Int.natAbs_dvd_natAbs.mpr (by simpa using h)

private lemma pairwise_from_gcd3_pow {a b c : ℤ} {p q r : ℕ}
    (heq : a ^ p + b ^ q = c ^ r)
    (hgcd : Nat.gcd (a ^ p).natAbs (Nat.gcd (b ^ q).natAbs (c ^ r).natAbs) = 1) :
    Nat.Coprime (a ^ p).natAbs (b ^ q).natAbs ∧
    Nat.Coprime (b ^ q).natAbs (c ^ r).natAbs ∧
    Nat.Coprime (a ^ p).natAbs (c ^ r).natAbs := by
  let A := (a ^ p).natAbs
  let B := (b ^ q).natAbs
  let C := (c ^ r).natAbs
  have hABC : Nat.gcd A (Nat.gcd B C) = 1 := hgcd
  have hAB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓA : ℓ ∣ A := hℓdvd.trans (Nat.gcd_dvd_left A B)
    have hℓB : ℓ ∣ B := hℓdvd.trans (Nat.gcd_dvd_right A B)
    have hℓap := dvd_of_dvd_natAbs_pow ℓ a p (by simpa [A] using hℓA)
    have hℓbq := dvd_of_dvd_natAbs_pow ℓ b q (by simpa [B] using hℓB)
    have hℓcr : (ℓ : ℤ) ∣ c ^ r := by rw [← heq]; exact dvd_add hℓap hℓbq
    have hℓC := natAbs_pow_dvd_of_dvd ℓ c r hℓcr
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3; exact hℓprime.not_dvd_one hℓg3
  have hBC : Nat.Coprime B C := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓB : ℓ ∣ B := hℓdvd.trans (Nat.gcd_dvd_left B C)
    have hℓC : ℓ ∣ C := hℓdvd.trans (Nat.gcd_dvd_right B C)
    have hℓbq := dvd_of_dvd_natAbs_pow ℓ b q (by simpa [B] using hℓB)
    have hℓcr := dvd_of_dvd_natAbs_pow ℓ c r (by simpa [C] using hℓC)
    have hℓap : (ℓ : ℤ) ∣ a ^ p := by
      have ht : (ℓ : ℤ) ∣ (a ^ p + b ^ q) - b ^ q := dvd_sub (by simpa [← heq] using hℓcr) hℓbq
      convert ht using 1 <;> ring
    have hℓA := natAbs_pow_dvd_of_dvd ℓ a p hℓap
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3; exact hℓprime.not_dvd_one hℓg3
  have hAC : Nat.Coprime A C := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓA : ℓ ∣ A := hℓdvd.trans (Nat.gcd_dvd_left A C)
    have hℓC : ℓ ∣ C := hℓdvd.trans (Nat.gcd_dvd_right A C)
    have hℓap := dvd_of_dvd_natAbs_pow ℓ a p (by simpa [A] using hℓA)
    have hℓcr := dvd_of_dvd_natAbs_pow ℓ c r (by simpa [C] using hℓC)
    have hℓbq : (ℓ : ℤ) ∣ b ^ q := by
      have ht : (ℓ : ℤ) ∣ (a ^ p + b ^ q) - a ^ p := dvd_sub (by simpa [← heq] using hℓcr) hℓap
      convert ht using 1 <;> ring
    have hℓB := natAbs_pow_dvd_of_dvd ℓ b q hℓbq
    have hℓg3 : ℓ ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hℓA (Nat.dvd_gcd hℓB hℓC)
    rw [hABC] at hℓg3; exact hℓprime.not_dvd_one hℓg3
  exact ⟨hAB, hBC, hAC⟩

private lemma exists_eps (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hsum : (1 : ℚ)/p + 1/q + 1/r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ((1:ℝ)/p + 1/q + 1/r) * (1 + ε) < 1 := by
  let σq : ℚ := (1 : ℚ)/p + 1/q + 1/r
  let σ : ℝ := (σq : ℝ)
  have hσ_eq : σ = (1:ℝ)/p + 1/q + 1/r := by dsimp [σ, σq]; norm_num
  have hσlt : σ < 1 := by dsimp [σ, σq]; exact_mod_cast hsum
  have hσpos : 0 < σ := by rw [hσ_eq]; positivity
  let ε : ℝ := (1 - σ) / (2 * σ)
  refine ⟨ε, ?_, ?_⟩
  · dsimp [ε]; positivity
  · rw [← hσ_eq]; dsimp [ε]
    have hcalc : σ * (1 + (1 - σ) / (2 * σ)) = (1 + σ) / 2 := by field_simp [ne_of_gt hσpos]; ring
    rw [hcalc]; linarith

private lemma rad_le_Msigma (a b c p q r M : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hMpos : 0 < M)
    (haM : a^p ≤ M) (hbM : b^q ≤ M) (hcM : c^r ≤ M) :
    (radicalDM (a^p * b^q * c^r) : ℝ) ≤ (M:ℝ) ^ ((1:ℝ)/p + 1/q + 1/r) := by
  have hradeq := rad_pow_eq a b c p q r ha hb hc (ne_of_gt hp) (ne_of_gt hq) (ne_of_gt hr)
  rw [hradeq]
  have hMposR : 0 < (M:ℝ) := by exact_mod_cast hMpos
  have hrnat : (radicalDM (a*b*c) : ℝ) ≤ (a*b*c : ℕ) := by exact_mod_cast rad_three_le a b c ha hb hc
  have ha_le : (a:ℝ) ≤ (M:ℝ)^((1:ℝ)/p) := by
    have hpa : (a:ℝ)^(p:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast haM
    have hz : 0 < (p:ℝ) := by exact_mod_cast hp
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (a:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/p = (p:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hpa
  have hb_le : (b:ℝ) ≤ (M:ℝ)^((1:ℝ)/q) := by
    have hqb : (b:ℝ)^(q:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast hbM
    have hz : 0 < (q:ℝ) := by exact_mod_cast hq
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (b:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/q = (q:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hqb
  have hc_le : (c:ℝ) ≤ (M:ℝ)^((1:ℝ)/r) := by
    have hrc : (c:ℝ)^(r:ℝ) ≤ (M:ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]; exact_mod_cast hcM
    have hz : 0 < (r:ℝ) := by exact_mod_cast hr
    have hiff := Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ (c:ℝ)) (by positivity : 0 ≤ (M:ℝ)) hz
    have hinv : (1:ℝ)/r = (r:ℝ)⁻¹ := by field_simp
    rw [hinv]; exact hiff.mpr hrc
  have habc_le : (a*b*c : ℕ) ≤ (M:ℝ)^((1:ℝ)/p+1/q+1/r) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      (a:ℝ)*(b:ℝ)*(c:ℝ) ≤ (M:ℝ)^((1:ℝ)/p)*(M:ℝ)^((1:ℝ)/q)*(M:ℝ)^((1:ℝ)/r) := by gcongr
      _ = (M:ℝ)^((1:ℝ)/p+1/q+1/r) := by rw [← Real.rpow_add hMposR, ← Real.rpow_add hMposR]
  exact hrnat.trans habc_le

private lemma clamp (rad M σ ε : ℝ) (hM : 1 < M) (hrad0 : 0 ≤ rad)
    (hrad : rad ≤ M ^ σ) (hσeps : σ * (1+ε) < 1) (hε : 0 < ε) : rad ^ (1+ε) < M := by
  have h1pe : 0 < 1 + ε := by linarith
  calc
    rad ^ (1+ε) ≤ (M ^ σ) ^ (1+ε) := Real.rpow_le_rpow hrad0 hrad (le_of_lt h1pe)
    _ = M ^ (σ * (1+ε)) := by rw [← Real.rpow_mul (by positivity : 0 ≤ M)]
    _ < M ^ 1 := Real.rpow_lt_rpow_of_exponent_lt hM hσeps
    _ = M := Real.rpow_one M

private lemma proj_finite {S : Set (ℕ × ℕ × ℕ)} (hS : S.Finite) :
    {n : ℕ | ∃ t ∈ S, n = t.1 ∨ n = t.2.1 ∨ n = t.2.2}.Finite := by
  let f1 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.1
  let f2 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.1
  let f3 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.2
  have hU : (f1 '' S ∪ f2 '' S ∪ f3 '' S : Set ℕ).Finite := ((hS.image f1).union (hS.image f2)).union (hS.image f3)
  convert hU using 1
  ext n
  simp only [f1, f2, f3, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨x, y, z⟩, ht, hn⟩
    rcases hn with hn1 | hn2 | hn3
    · exact Or.inl (Or.inl ⟨(x, y, z), ht, hn1.symm⟩)
    · exact Or.inl (Or.inr ⟨(x, y, z), ht, hn2.symm⟩)
    · exact Or.inr ⟨(x, y, z), ht, hn3.symm⟩
  · intro hn
    rcases hn with hn | hn
    · rcases hn with hn | hn
      · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inl heq.symm⟩
      · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inl heq.symm)⟩
    · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inr heq.symm)⟩

private lemma triples_of_finite {S : Set ℕ} (hS : S.Finite) :
    {t : ℕ × ℕ × ℕ | t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S}.Finite := by
  have h1 : (S ×ˢ (S ×ˢ S) : Set (ℕ × (ℕ × ℕ))).Finite := hS.prod (hS.prod hS)
  convert h1 using 1
  ext t; simp

private lemma natAbs_fiber_finite (k : ℕ) : {z : ℤ | z.natAbs = k}.Finite := by
  have hsub : {z : ℤ | z.natAbs = k} ⊆ ({(k:ℤ), -(k:ℤ)} : Set ℤ) := by
    intro z hz
    have hz' : z.natAbs = k := hz
    rw [Int.natAbs_eq_iff] at hz'
    rcases hz' with h | h <;> simp [h]
  exact (Set.toFinite ({(k:ℤ), -(k:ℤ)} : Set ℤ)).subset hsub


private lemma int_eq_of_natAbs_eq_of_sign {z w : ℤ} (h : z.natAbs = w.natAbs)
    (hs : (0 ≤ z) ↔ (0 ≤ w)) : z = w := by
  by_cases hz : 0 ≤ z
  · have hw : 0 ≤ w := hs.mp hz
    rw [← Int.ofNat_natAbs_of_nonneg hz, ← Int.ofNat_natAbs_of_nonneg hw, h]
  · have hw : ¬ 0 ≤ w := by intro hw'; exact hz (hs.mpr hw')
    have hneg : -z = -w := by
      rw [← Int.ofNat_natAbs_of_nonneg (by linarith : 0 ≤ -z), ← Int.ofNat_natAbs_of_nonneg (by linarith : 0 ≤ -w)]
      simp [Int.natAbs_neg, h]
    linarith


private lemma gcd3_pow {a b c : ℕ} {p_ q_ r_ : ℕ}
    (h : Nat.gcd a (Nat.gcd b c) = 1) :
    Nat.gcd (a^p_) (Nat.gcd (b^q_) (c^r_)) = 1 := by
  apply Nat.coprime_iff_gcd_eq_one.mp
  by_contra hne
  obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
  have hℓap : ℓ ∣ a^p_ := hℓdvd.trans (Nat.gcd_dvd_left (a^p_) (Nat.gcd (b^q_) (c^r_)))
  have hℓgcd : ℓ ∣ Nat.gcd (b^q_) (c^r_) := hℓdvd.trans (Nat.gcd_dvd_right (a^p_) (Nat.gcd (b^q_) (c^r_)))
  have hℓbq : ℓ ∣ b^q_ := hℓgcd.trans (Nat.gcd_dvd_left (b^q_) (c^r_))
  have hℓcr : ℓ ∣ c^r_ := hℓgcd.trans (Nat.gcd_dvd_right (b^q_) (c^r_))
  have hℓa : ℓ ∣ a := hℓprime.dvd_of_dvd_pow hℓap
  have hℓb : ℓ ∣ b := hℓprime.dvd_of_dvd_pow hℓbq
  have hℓc : ℓ ∣ c := hℓprime.dvd_of_dvd_pow hℓcr
  have hℓg3 : ℓ ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hℓa (Nat.dvd_gcd hℓb hℓc)
  rw [h] at hℓg3
  exact hℓprime.not_dvd_one hℓg3

private lemma eq_one_of_pow_natAbs_eq_of_coprime {a b : ℤ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hc : Nat.Coprime a.natAbs b.natAbs)
    (h : (a ^ q).natAbs = (b ^ r).natAbs) : a.natAbs = 1 ∧ b.natAbs = 1 := by
  have ha0 : a.natAbs ≠ 0 := by
    intro ha
    have haz : a = 0 := by exact_mod_cast (Int.natAbs_eq_zero.mp ha)
    subst a
    have hzero : (b ^ r).natAbs = 0 := by
      simpa [ne_of_gt hq] using h.symm
    have hbz : b.natAbs = 0 := by
      by_contra hb
      have hbp : 0 < b.natAbs ^ r := pow_pos (Nat.pos_of_ne_zero hb) r
      have hpos : 0 < (b ^ r).natAbs := by simpa [Int.natAbs_pow] using hbp
      omega
    rw [Nat.coprime_iff_gcd_eq_one] at hc
    rw [ha, hbz] at hc
    norm_num at hc
  have ha1 : a.natAbs = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓp, hℓa⟩ := Nat.exists_prime_and_dvd hne
    have hℓaq : ℓ ∣ a.natAbs ^ q := dvd_pow hℓa (ne_of_gt hq)
    have hℓA : ℓ ∣ (a ^ q).natAbs := by simpa [Int.natAbs_pow] using hℓaq
    have hℓB : ℓ ∣ (b ^ r).natAbs := by simpa [← h] using hℓA
    have hℓbr : ℓ ∣ b.natAbs ^ r := by simpa [Int.natAbs_pow] using hℓB
    have hℓb : ℓ ∣ b.natAbs := hℓp.dvd_of_dvd_pow hℓbr
    have hg : ℓ ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd hℓa hℓb
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hg
    exact hℓp.not_dvd_one hg
  have hb1 : b.natAbs = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓp, hℓb⟩ := Nat.exists_prime_and_dvd hne
    have hℓbr : ℓ ∣ b.natAbs ^ r := dvd_pow hℓb (ne_of_gt hr)
    have hℓB : ℓ ∣ (b ^ r).natAbs := by simpa [Int.natAbs_pow] using hℓbr
    have hℓA : ℓ ∣ (a ^ q).natAbs := by simpa [h] using hℓB
    have hℓaq : ℓ ∣ a.natAbs ^ q := by simpa [Int.natAbs_pow] using hℓA
    have hℓa : ℓ ∣ a.natAbs := hℓp.dvd_of_dvd_pow hℓaq
    have hg : ℓ ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd hℓa hℓb
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hg
    exact hℓp.not_dvd_one hg
  exact ⟨ha1, hb1⟩

private lemma abs_le_one_finite : {z : ℤ | z.natAbs ≤ 1}.Finite := by
  have hsub : {z : ℤ | z.natAbs ≤ 1} ⊆ ({(0 : ℤ), 1, -1} : Set ℤ) := by
    intro z hz
    have hcases : z.natAbs = 0 ∨ z.natAbs = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hz
    rcases hcases with h0 | h1
    · have : z = 0 := by exact_mod_cast (Int.natAbs_eq_zero.mp h0)
      simp [this]
    · rw [Int.natAbs_eq_iff] at h1
      rcases h1 with h1 | h1
      · simp [h1]
      · simp [h1]
  exact (Set.toFinite ({(0 : ℤ), 1, -1} : Set ℤ)).subset hsub

-- main
private theorem gfe_main (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hsum : (1 : ℚ) / p + 1 / q + 1 / r < 1) :
    {t : ℤ × ℤ × ℤ | t.1 ^ p + t.2.1 ^ q = t.2.2 ^ r ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}.Finite := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  obtain ⟨ε, hεpos, hσeps⟩ := exists_eps p q r hp0 hq0 hr0 hsum
  let σ : ℝ := (1 : ℝ) / p + 1 / q + 1 / r
  have hσeps' : σ * (1 + ε) < 1 := by simpa [σ] using hσeps
  let S := {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}
  have hSfinite : S.Finite := ABC_Conjecture ε hεpos
  let P := {n : ℕ | ∃ t ∈ S, n = t.1 ∨ n = t.2.1 ∨ n = t.2.2}
  have hPfinite : P.Finite := proj_finite hSfinite
  let Good : Set (ℕ × ℕ × ℕ) := {t | t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P}
  have hGood : Good.Finite := triples_of_finite hPfinite
  let Sol := {t : ℤ × ℤ × ℤ | t.1 ^ p + t.2.1 ^ q = t.2.2 ^ r ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}
  let Deg := {t : ℤ × ℤ × ℤ | t ∈ Sol ∧ (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0)}
  have hDeg : Deg.Finite := by
    let Small : Set ℤ := {z | z.natAbs ≤ 1}
    have hSmall : Small.Finite := by simpa [Small] using abs_le_one_finite
    have hSub : Deg ⊆ Small ×ˢ (Small ×ˢ Small) := by
      intro t ht
      rcases ht with ⟨⟨heq, hgcd⟩, hzero⟩
      rcases hzero with hz1 | hz2 | hz3
      · have hg : Nat.gcd t.2.1.natAbs t.2.2.natAbs = 1 := by simpa [hz1] using hgcd
        have heq' : t.2.1 ^ q = t.2.2 ^ r := by simpa [hz1, ne_of_gt hp0] using heq
        have hnat : (t.2.1 ^ q).natAbs = (t.2.2 ^ r).natAbs := congrArg Int.natAbs heq'
        have hcop : Nat.Coprime t.2.1.natAbs t.2.2.natAbs := Nat.coprime_iff_gcd_eq_one.mpr hg
        rcases eq_one_of_pow_natAbs_eq_of_coprime hq0 hr0 hcop hnat with ⟨hb1, hc1⟩
        exact ⟨by simp [hz1, Small], by simp [Small, hb1], by simp [Small, hc1]⟩
      · have hg : Nat.gcd t.1.natAbs t.2.2.natAbs = 1 := by simpa [hz2] using hgcd
        have heq' : t.1 ^ p = t.2.2 ^ r := by simpa [hz2, ne_of_gt hq0] using heq
        have hnat : (t.1 ^ p).natAbs = (t.2.2 ^ r).natAbs := congrArg Int.natAbs heq'
        have hcop : Nat.Coprime t.1.natAbs t.2.2.natAbs := Nat.coprime_iff_gcd_eq_one.mpr hg
        rcases eq_one_of_pow_natAbs_eq_of_coprime hp0 hr0 hcop hnat with ⟨ha1, hc1⟩
        exact ⟨by simp [Small, ha1], by simp [hz2, Small], by simp [Small, hc1]⟩
      · have hg : Nat.gcd t.1.natAbs t.2.1.natAbs = 1 := by simpa [hz3] using hgcd
        have heq0 : t.1 ^ p + t.2.1 ^ q = 0 := by simpa [hz3, ne_of_gt hr0] using heq
        have heq' : t.1 ^ p = -t.2.1 ^ q := by linarith
        have hnat : (t.1 ^ p).natAbs = (t.2.1 ^ q).natAbs := by
          rw [heq', Int.natAbs_neg]
        have hcop : Nat.Coprime t.1.natAbs t.2.1.natAbs := Nat.coprime_iff_gcd_eq_one.mpr hg
        rcases eq_one_of_pow_natAbs_eq_of_coprime hp0 hq0 hcop hnat with ⟨ha1, hb1⟩
        exact ⟨by simp [Small, ha1], by simp [Small, hb1], by simp [hz3, Small]⟩
    exact (hSmall.prod (hSmall.prod hSmall)).subset hSub
  let NonDeg := {t : ℤ × ℤ × ℤ | t ∈ Sol ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0}
  let F : (ℤ × ℤ × ℤ) → (ℕ × ℕ × ℕ) :=
    fun t => ((t.1 ^ p).natAbs, (t.2.1 ^ q).natAbs, (t.2.2 ^ r).natAbs)
  have hNDimage : F '' NonDeg ⊆ Good := by
    intro q hq
    rcases hq with ⟨t, ht, rfl⟩
    rcases ht with ⟨htSol, ht1, ht2, ht3⟩
    rcases htSol with ⟨heq, hgcd⟩
    let A : ℕ := (t.1 ^ p).natAbs
    let B : ℕ := (t.2.1 ^ q).natAbs
    let C : ℕ := (t.2.2 ^ r).natAbs
    have ha0 : 0 < t.1.natAbs := by
      have hn : t.1.natAbs ≠ 0 := by
        intro hz
        apply ht1
        exact_mod_cast (Int.natAbs_eq_zero.mp hz)
      exact Nat.pos_of_ne_zero hn
    have hb0 : 0 < t.2.1.natAbs := by
      have hn : t.2.1.natAbs ≠ 0 := by
        intro hz
        apply ht2
        exact_mod_cast (Int.natAbs_eq_zero.mp hz)
      exact Nat.pos_of_ne_zero hn
    have hc0 : 0 < t.2.2.natAbs := by
      have hn : t.2.2.natAbs ≠ 0 := by
        intro hz
        apply ht3
        exact_mod_cast (Int.natAbs_eq_zero.mp hz)
      exact Nat.pos_of_ne_zero hn
    have hApos : 0 < A := by
      have hpos : 0 < t.1.natAbs ^ p := pow_pos ha0 p
      simpa [A, Int.natAbs_pow] using hpos
    have hBpos : 0 < B := by
      have hpos : 0 < t.2.1.natAbs ^ q := pow_pos hb0 q
      simpa [B, Int.natAbs_pow] using hpos
    have hCpos : 0 < C := by
      have hpos : 0 < t.2.2.natAbs ^ r := pow_pos hc0 r
      simpa [C, Int.natAbs_pow] using hpos
    have hgcd_pow : Nat.gcd (t.1 ^ p).natAbs (Nat.gcd (t.2.1 ^ q).natAbs (t.2.2 ^ r).natAbs) = 1 := by
      simpa [Int.natAbs_pow] using
        (gcd3_pow (a := t.1.natAbs) (b := t.2.1.natAbs) (c := t.2.2.natAbs)
          (p_ := p) (q_ := q) (r_ := r) hgcd)
    have hpw := pairwise_from_gcd3_pow (a := t.1) (b := t.2.1) (c := t.2.2)
      (p := p) (q := q) (r := r) heq hgcd_pow
    have habs := abs_sum_case (t.1 ^ p) (t.2.1 ^ q) (t.2.2 ^ r) heq
    have memS : ∀ {X Y Z : ℕ}, 0 < X → 0 < Y → 0 < Z →
        Nat.Coprime X Y → Nat.Coprime Y Z → Nat.Coprime X Z →
        X + Y = Z → (radicalDM (X * Y * Z) : ℝ) ≤ (Z : ℝ) ^ σ →
        1 < Z → (X, Y, Z) ∈ S := by
      intro X Y Z hX hY hZ hXY hYZ hXZ hXYZ hrad hZ1
      refine ⟨hX, hY, hZ, ?_, hXYZ, ?_⟩
      · intro x hx y hy hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals try contradiction
        · exact hXY
        · exact hXZ
        · exact hXY.symm
        · exact hYZ
        · exact hXZ.symm
        · exact hYZ.symm
      · have h1pe : 0 < 1 + ε := by linarith
        calc
          (radicalDM (X * Y * Z) : ℝ) ^ (1 + ε)
              ≤ ((Z : ℝ) ^ σ) ^ (1 + ε) :=
                Real.rpow_le_rpow (by positivity) hrad (le_of_lt h1pe)
          _ = (Z : ℝ) ^ (σ * (1 + ε)) := by
                rw [← Real.rpow_mul (by positivity : 0 ≤ (Z : ℝ))]
          _ < (Z : ℝ) ^ 1 :=
                Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hZ1 : (1 : ℝ) < (Z : ℝ)) hσeps'
          _ = (Z : ℝ) := Real.rpow_one _
    have hABC : A ∈ P ∧ B ∈ P ∧ C ∈ P := by
      rcases habs with hABeq | hACeq | hBceq
      · have hsum : A + B = C := by simpa [A, B, C] using hABeq
        have hAle : A ≤ C := by omega
        have hBle : B ≤ C := by omega
        have hC1 : 1 < C := by omega
        have hrad_le : (radicalDM (A * B * C) : ℝ) ≤ (C : ℝ) ^ σ := by
          have hperm : A * B * C = t.1.natAbs ^ p * t.2.1.natAbs ^ q * t.2.2.natAbs ^ r := by
            simpa [A, B, C, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm]
          rw [hperm]
          exact rad_le_Msigma t.1.natAbs t.2.1.natAbs t.2.2.natAbs p q r C
            ha0 hb0 hc0 hp0 hq0 hr0 hCpos
            (by simpa [A, Int.natAbs_pow] using hAle)
            (by simpa [B, Int.natAbs_pow] using hBle)
            (by simp [C, Int.natAbs_pow] : t.2.2.natAbs ^ r ≤ C)
        have hmem : (A, B, C) ∈ S := memS hApos hBpos hCpos hpw.1 hpw.2.1 hpw.2.2 hsum hrad_le hC1
        exact ⟨⟨(A, B, C), hmem, Or.inl rfl⟩,
          ⟨(A, B, C), hmem, Or.inr (Or.inl rfl)⟩,
          ⟨(A, B, C), hmem, Or.inr (Or.inr rfl)⟩⟩
      · have hsum : A + C = B := by simpa [A, B, C] using hACeq
        have hAle : A ≤ B := by omega
        have hCle : C ≤ B := by omega
        have hB1 : 1 < B := by omega
        have hrad_le : (radicalDM (A * C * B) : ℝ) ≤ (B : ℝ) ^ σ := by
          have hperm : A * C * B = t.1.natAbs ^ p * t.2.1.natAbs ^ q * t.2.2.natAbs ^ r := by
            simpa [A, B, C, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm]
          rw [hperm]
          exact rad_le_Msigma t.1.natAbs t.2.1.natAbs t.2.2.natAbs p q r B
            ha0 hb0 hc0 hp0 hq0 hr0 hBpos
            (by simpa [A, Int.natAbs_pow] using hAle)
            (by simpa [B, Int.natAbs_pow] using le_rfl)
            (by simpa [C, Int.natAbs_pow] using hCle)
        have hmem : (A, C, B) ∈ S := memS hApos hCpos hBpos hpw.2.2 hpw.2.1.symm hpw.1 hsum hrad_le hB1
        exact ⟨⟨(A, C, B), hmem, Or.inl rfl⟩,
          ⟨(A, C, B), hmem, Or.inr (Or.inr rfl)⟩,
          ⟨(A, C, B), hmem, Or.inr (Or.inl rfl)⟩⟩
      · have hsum : B + C = A := by simpa [A, B, C] using hBceq
        have hBle : B ≤ A := by omega
        have hCle : C ≤ A := by omega
        have hA1 : 1 < A := by omega
        have hrad_le : (radicalDM (B * C * A) : ℝ) ≤ (A : ℝ) ^ σ := by
          have hperm : B * C * A = t.1.natAbs ^ p * t.2.1.natAbs ^ q * t.2.2.natAbs ^ r := by
            simpa [A, B, C, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm]
          rw [hperm]
          exact rad_le_Msigma t.1.natAbs t.2.1.natAbs t.2.2.natAbs p q r A
            ha0 hb0 hc0 hp0 hq0 hr0 hApos
            (by simp [A, Int.natAbs_pow] : t.1.natAbs ^ p ≤ A)
            (by simpa [B, Int.natAbs_pow] using hBle)
            (by simpa [C, Int.natAbs_pow] using hCle)
        have hmem : (B, C, A) ∈ S := memS hBpos hCpos hApos hpw.2.1 hpw.2.2.symm hpw.1.symm hsum hrad_le hA1
        exact ⟨⟨(B, C, A), hmem, Or.inr (Or.inr rfl)⟩,
          ⟨(B, C, A), hmem, Or.inl rfl⟩,
          ⟨(B, C, A), hmem, Or.inr (Or.inl rfl)⟩⟩
    exact hABC
  let SG : (ℤ × ℤ × ℤ) → (Bool × Bool × Bool) :=
    fun t => (decide (0 ≤ t.1), decide (0 ≤ t.2.1), decide (0 ≤ t.2.2))
  let H : (ℤ × ℤ × ℤ) → ((ℕ × ℕ × ℕ) × (Bool × Bool × Bool)) :=
    fun t => (F t, SG t)
  have hHinj : Set.InjOn H Sol := by
    intro t1 ht1 t2 ht2 hH
    have hFeq : F t1 = F t2 := congrArg Prod.fst hH
    have hSGe : SG t1 = SG t2 := congrArg Prod.snd hH
    have hna : t1.1.natAbs = t2.1.natAbs := by
      have hpow : (t1.1 ^ p).natAbs = (t2.1 ^ p).natAbs := by
        simpa [F] using congrArg Prod.fst hFeq
      have h' : t1.1.natAbs ^ p = t2.1.natAbs ^ p := by
        simpa [Int.natAbs_pow] using hpow
      exact Nat.pow_left_injective (ne_of_gt hp0) h'
    have hnb : t1.2.1.natAbs = t2.2.1.natAbs := by
      have hpow : (t1.2.1 ^ q).natAbs = (t2.2.1 ^ q).natAbs := by
        simpa [F] using congrArg (fun x => x.2.1) hFeq
      have h' : t1.2.1.natAbs ^ q = t2.2.1.natAbs ^ q := by
        simpa [Int.natAbs_pow] using hpow
      exact Nat.pow_left_injective (ne_of_gt hq0) h'
    have hnc : t1.2.2.natAbs = t2.2.2.natAbs := by
      have hpow : (t1.2.2 ^ r).natAbs = (t2.2.2 ^ r).natAbs := by
        simpa [F] using congrArg (fun x => x.2.2) hFeq
      have h' : t1.2.2.natAbs ^ r = t2.2.2.natAbs ^ r := by
        simpa [Int.natAbs_pow] using hpow
      exact Nat.pow_left_injective (ne_of_gt hr0) h'
    have hs1 : (0 ≤ t1.1) ↔ (0 ≤ t2.1) := by
      have hb := congrArg Prod.fst hSGe
      simpa [SG] using hb
    have hs2 : (0 ≤ t1.2.1) ↔ (0 ≤ t2.2.1) := by
      have hb := congrArg (fun x => x.2.1) hSGe
      simpa [SG] using hb
    have hs3 : (0 ≤ t1.2.2) ↔ (0 ≤ t2.2.2) := by
      have hb := congrArg (fun x => x.2.2) hSGe
      simpa [SG] using hb
    ext <;> (apply int_eq_of_natAbs_eq_of_sign <;> assumption)
  have hHimage : (H '' Sol).Finite := by
    have hDegImg : (H '' Deg).Finite := hDeg.image H
    have hNDimg : (H '' NonDeg).Finite := by
      have hsub : H '' NonDeg ⊆ Good ×ˢ (Set.univ : Set (Bool × Bool × Bool)) := by
        intro q hq
        rcases hq with ⟨t, ht, rfl⟩
        have htF : F t ∈ Good := hNDimage ⟨t, ht, rfl⟩
        exact ⟨htF, trivial⟩
      exact (hGood.prod (Set.toFinite _)).subset hsub
    have hcover : H '' Sol ⊆ H '' Deg ∪ H '' NonDeg := by
      intro y hy
      rcases hy with ⟨t, htSol, rfl⟩
      by_cases hz1 : t.1 = 0
      · exact Or.inl ⟨t, ⟨htSol, Or.inl hz1⟩, rfl⟩
      · by_cases hz2 : t.2.1 = 0
        · exact Or.inl ⟨t, ⟨htSol, Or.inr (Or.inl hz2)⟩, rfl⟩
        · by_cases hz3 : t.2.2 = 0
          · exact Or.inl ⟨t, ⟨htSol, Or.inr (Or.inr hz3)⟩, rfl⟩
          · exact Or.inr ⟨t, ⟨htSol, hz1, hz2, hz3⟩, rfl⟩
    exact (hDegImg.union hNDimg).subset hcover
  exact Set.Finite.of_finite_image hHimage hHinj

end GFE

theorem solution (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hsum : (1 : ℚ) / p + 1 / q + 1 / r < 1) :
    {t : ℤ × ℤ × ℤ | t.1 ^ p + t.2.1 ^ q = t.2.2 ^ r ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}.Finite := by
  exact GFE.gfe_main p q r hp hq hr hsum
