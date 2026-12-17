-- Prove2me | solution 1 for ManyBodyChirality.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:17:12.096262+00:00
-- url     : https://prove2.me/submissions/cff31a14-9544-4bc5-8ab9-0b4160d813b5

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

open ManyBodyChirality

/-- `ω_d ^ n` only depends on `n` modulo `d`. -/
private lemma mbc6_omega_zpow_congr (d : ℕ) (hd : 0 < d) (n n' : ℤ)
    (h : (n : ZMod d) = (n' : ZMod d)) : omega d ^ n = omega d ^ n' := by
  have hprim : IsPrimitiveRoot (omega d) d := by
    unfold omega
    exact Complex.isPrimitiveRoot_exp d hd.ne'
  have hne : omega d ≠ 0 := hprim.ne_zero hd.ne'
  have hdvd : (d : ℤ) ∣ n - n' := (ZMod.intCast_eq_intCast_iff_dvd_sub n' n d).mp h.symm
  have h1 : omega d ^ (n - n') = 1 := (hprim.zpow_eq_one_iff_dvd _).mpr hdvd
  calc omega d ^ n = omega d ^ (n - n' + n') := by ring_nf
    _ = omega d ^ (n - n') * omega d ^ n' := zpow_add₀ hne _ _
    _ = omega d ^ n' := by rw [h1, one_mul]

/-- Complex conjugation inverts `ω_d`. -/
private lemma mbc6_star_omega_zpow (d : ℕ) (n : ℤ) : star (omega d ^ n) = omega d ^ (-n) := by
  have hconj : star (omega d) = (omega d)⁻¹ := by
    unfold omega
    rw [← Complex.exp_neg]
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  rw [star_zpow₀, hconj, _root_.inv_zpow']

/-- Hensel step for `X ^ 2 + c` at an odd prime `p`, at a root that is a unit mod `p`. -/
private lemma mbc6_hensel_step (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (c x : ℤ)
    (hpx : ¬ (p : ℤ) ∣ x) (hx : (p : ℤ) ^ (j + 1) ∣ x ^ 2 + c) :
    ∃ y : ℤ, ¬ (p : ℤ) ∣ y ∧ (p : ℤ) ^ (j + 2) ∣ y ^ 2 + c := by
  obtain ⟨t, ht⟩ := hx
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hndvd : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · exact hp2' h
    · exact hpx h
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (2 * x) := (Prime.coprime_iff_not_dvd hpz).mpr hndvd
  refine ⟨x - t * b * (p : ℤ) ^ (j + 1), ?_, ?_⟩
  · intro h
    apply hpx
    have h2 : (p : ℤ) ∣ t * b * (p : ℤ) ^ (j + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero j)) _
    have := dvd_add h h2
    simpa using this
  · refine ⟨t * a + t ^ 2 * b ^ 2 * (p : ℤ) ^ j, ?_⟩
    linear_combination ht - (p : ℤ) ^ (j + 1) * t * hab

/-- For an odd prime `p` and `n ≥ 1`, `-1` is a sum of two squares modulo `p ^ n`. -/
private lemma mbc6_two_sq_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    ∃ α β : ℤ, ¬ (p : ℤ) ∣ α ∧ (p : ℤ) ^ (n + 1) ∣ α ^ 2 + (β ^ 2 + 1) := by
  induction n with
  | zero =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
    have key : ∀ u v : ZMod p, u ^ 2 + v ^ 2 = -1 → u ≠ 0 →
        ∃ α β : ℤ, ¬ (p : ℤ) ∣ α ∧ (p : ℤ) ^ (0 + 1) ∣ α ^ 2 + (β ^ 2 + 1) := by
      intro u v huv hu
      refine ⟨(ZMod.cast u : ℤ), (ZMod.cast v : ℤ), ?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_cast]
        exact hu
      · rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        linear_combination huv
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro rfl
        rw [ha] at hab
        simp at hab
      exact key b a (by linear_combination hab) hb
    · exact key a b hab ha
  | succ n ih =>
    obtain ⟨α, β, hα, hdvd⟩ := ih
    obtain ⟨y, hy, hydvd⟩ := mbc6_hensel_step p hp hp2 n (β ^ 2 + 1) α hα hdvd
    exact ⟨y, β, hy, hydvd⟩

/-- For every odd `d`, `-1` is a sum of two squares in `ZMod d`. -/
private lemma mbc6_two_sq_odd (d : ℕ) (hd : Odd d) : ∃ α β : ZMod d, α ^ 2 + β ^ 2 = -1 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even (2 ^ n) := (Nat.even_pow' hn.ne').mpr even_two
      exact (Nat.not_even_iff_odd.mpr hd) this
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨α, β, -, hdvd⟩ := mbc6_two_sq_prime_pow p hp hp2 k
    refine ⟨(α : ZMod (p ^ (k + 1))), (β : ZMod (p ^ (k + 1))), ?_⟩
    have h0 : ((α ^ 2 + (β ^ 2 + 1) : ℤ) : ZMod (p ^ (k + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdvd
    push_cast at h0
    linear_combination h0
  | zero => exact absurd hd (by decide)
  | one => exact ⟨0, 0, Subsingleton.elim _ _⟩
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp hd
    obtain ⟨α₁, β₁, h₁⟩ := iha hoa
    obtain ⟨α₂, β₂, h₂⟩ := ihb hob
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (α₁, α₂), e.symm (β₁, β₂), ?_⟩
    rw [← map_pow, ← map_pow, ← map_add]
    have : ((α₁, α₂) : ZMod a × ZMod b) ^ 2 + ((β₁, β₂) : ZMod a × ZMod b) ^ 2 = -1 := by
      ext
      · simp [h₁]
      · simp [h₂]
    rw [this, map_neg, map_one]

/-- **Theorem 6 (Stacking odd d)** (arXiv:2606.20472v1, p. 67). For odd `d`,
`ℤ_d^{(1)} ⊠ ℤ_d^{(1)}` is mirror invariant. -/
theorem solution (d : ℕ) (hd : Odd d) :
    (AnyonTheory.tensor (Zkd d 1) (Zkd d 1)).MirrorInvariant := by
  have hd0 : 0 < d := hd.pos
  obtain ⟨α, β, hαβ⟩ := mbc6_two_sq_odd d hd
  let E : (ZMod d × ZMod d) ≃+ (ZMod d × ZMod d) :=
    { toFun := fun x => (α * x.1 + β * x.2, β * x.1 - α * x.2)
      invFun := fun x => (-(α * x.1 + β * x.2), -(β * x.1 - α * x.2))
      left_inv := by
        intro x
        ext
        · simp only
          linear_combination (-x.1) * hαβ
        · simp only
          linear_combination (-x.2) * hαβ
      right_inv := by
        intro x
        ext
        · simp only
          linear_combination (-x.1) * hαβ
        · simp only
          linear_combination (-x.2) * hαβ
      map_add' := by
        intro x y
        ext
        · simp only [Prod.fst_add, Prod.snd_add]; ring
        · simp only [Prod.fst_add, Prod.snd_add]; ring }
  refine ⟨E, fun x => ?_⟩
  change ZMod d × ZMod d at x
  show star (omega d ^ ((1 : ℤ) * (((E x).1).val : ℤ) ^ 2) *
      omega d ^ ((1 : ℤ) * (((E x).2).val : ℤ) ^ 2)) =
    omega d ^ ((1 : ℤ) * ((x.1).val : ℤ) ^ 2) * omega d ^ ((1 : ℤ) * ((x.2).val : ℤ) ^ 2)
  have hne : omega d ≠ 0 := by unfold omega; exact Complex.exp_ne_zero _
  rw [star_mul', mbc6_star_omega_zpow, mbc6_star_omega_zpow, ← zpow_add₀ hne, ← zpow_add₀ hne]
  apply mbc6_omega_zpow_congr _ hd0
  have hNZ : NeZero d := ⟨hd0.ne'⟩
  have key : ∀ y : ZMod d, ((y.val : ℕ) : ZMod d) = y := fun y => ZMod.natCast_zmod_val y
  push_cast
  simp only [key]
  simp [E]
  linear_combination (-(x.1 ^ 2 + x.2 ^ 2)) * hαβ
