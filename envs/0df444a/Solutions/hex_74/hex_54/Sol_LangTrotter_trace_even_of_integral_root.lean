-- Prove2me | solution 1 for LangTrotter.trace_even_of_integral_root
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-08T02:39:17.738127+00:00
-- url     : https://prove2.me/submissions/546dc8d8-11bf-4854-842b-a6ce6ab60bb8

import Mathlib

/-!
The target statement is phrased with `LangTrotter.trace`, `LangTrotter.ModelGood`,
`LangTrotter.pointCount` and `LangTrotter.discriminant`, which are declared in the target theorem's
own preamble. They are restated verbatim below under the namespace `LangTrotterTraceEven`; each is a
plain `def` with the same body, so the statement of `solution` is definitionally equal to the
target.
-/

namespace LangTrotterTraceEven

noncomputable section

-- Integral short equation E : y² = x³ + A*x + B.
def discriminant (A B : ℤ) : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)

-- At primes p this is exactly 1 + the number of affine solutions over F_p.
def pointCount (A B : ℤ) (p : ℕ) : ℕ :=
  1 + Nat.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)}

def trace (A B : ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (pointCount A B p : ℤ)

def ModelGood (A B : ℤ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ (p : ℤ) ∣ discriminant A B

end

/-- A finite set carrying a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} (s : Finset α) (σ : α → α)
    (hmem : ∀ a ∈ s, σ a ∈ s) (hinv : ∀ a ∈ s, σ (σ a) = a) (hfix : ∀ a ∈ s, σ a ≠ a) :
    Even s.card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) (fun a _ => σ a)
    (fun _ _ => by decide) (fun a ha _ => hfix a ha) hmem (fun a ha => hinv a ha)
  simpa using h

/-- With a root `ρ` of `x³ + a x + b`, the cubic factors as `(x - ρ)(x² + ρ x + ρ² + a)`. -/
theorem cubic_factor {F : Type*} [Field F] (a b ρ : F) (hroot : ρ ^ 3 + a * ρ + b = 0) (x : F) :
    x ^ 3 + a * x + b = (x - ρ) * (x ^ 2 + ρ * x + ρ ^ 2 + a) := by
  have : x ^ 3 + a * x + b = (x - ρ) * (x ^ 2 + ρ * x + ρ ^ 2 + a) + (ρ ^ 3 + a * ρ + b) := by ring
  rw [this, hroot, add_zero]

/-- Over a field in which `2 ≠ 0`, if the cubic `x³ + a x + b` has a root `ρ` and the two factors
`3ρ² + a` and `3ρ² + 4a` of its discriminant are nonzero, then the affine curve
`y² = x³ + a x + b` has an odd number of points. -/
theorem odd_card_points {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a b ρ : F) (hroot : ρ ^ 3 + a * ρ + b = 0)
    (hD1 : 3 * ρ ^ 2 + a ≠ 0) (hD2 : 3 * ρ ^ 2 + 4 * a ≠ 0) :
    Odd (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card := by
  set T := Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b with hT
  have hmemT : ∀ x y : F, (x, y) ∈ T ↔ y ^ 2 = x ^ 3 + a * x + b := by
    intro x y; simp [hT]
  have hρT : (ρ, (0 : F)) ∈ T := by
    rw [hmemT, hroot]; ring
  -- the quadratic cofactor is invariant under `x ↦ -ρ - x`
  have hg : ∀ x : F, (-ρ - x) ^ 2 + ρ * (-ρ - x) + ρ ^ 2 + a = x ^ 2 + ρ * x + ρ ^ 2 + a := by
    intro x; ring
  -- a point `(x, 0)` other than `(ρ, 0)` has `x` a root of the quadratic cofactor
  have hquad : ∀ x : F, (x, (0 : F)) ∈ T → x ≠ ρ → x ^ 2 + ρ * x + ρ ^ 2 + a = 0 := by
    intro x hx hxρ
    rw [hmemT, cubic_factor a b ρ hroot x] at hx
    have h0 : (x - ρ) * (x ^ 2 + ρ * x + ρ ^ 2 + a) = 0 := by rw [← hx]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hxρ
    · exact h
  let σ : F × F → F × F := fun xy => if xy.2 = 0 then (-ρ - xy.1, 0) else (xy.1, -xy.2)
  have hU : Even (T.erase (ρ, 0)).card := by
    apply even_card_of_involution _ σ
    · -- `σ` preserves the set
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_erase] at hxy ⊢
      obtain ⟨hne, hxyT⟩ := hxy
      by_cases hy : y = 0
      · subst hy
        have hxρ : x ≠ ρ := fun h => hne (by rw [h])
        have hq := hquad x hxyT hxρ
        have hσ : σ (x, 0) = (-ρ - x, 0) := by simp [σ]
        rw [hσ]
        refine ⟨?_, ?_⟩
        · intro h
          have h1 : -ρ - x = ρ := (Prod.mk.injEq _ _ _ _ ▸ h).1
          apply hD1
          have hx : x = -2 * ρ := by linear_combination -h1
          rw [hx] at hq
          linear_combination hq
        · rw [hmemT, cubic_factor a b ρ hroot (-ρ - x), hg x, hq]; ring
      · have hσ : σ (x, y) = (x, -y) := by simp [σ, hy]
        rw [hσ]
        refine ⟨?_, ?_⟩
        · intro h
          have h1 : -y = 0 := (Prod.mk.injEq _ _ _ _ ▸ h).2
          exact hy (neg_eq_zero.mp h1)
        · rw [hmemT] at hxyT ⊢
          rw [← hxyT]; ring
    · -- `σ` is an involution
      rintro ⟨x, y⟩ hxy
      by_cases hy : y = 0
      · subst hy
        simp [σ]
      · have hy' : -y ≠ 0 := fun h => hy (neg_eq_zero.mp h)
        simp [σ, hy, hy']
    · -- `σ` has no fixed point
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_erase] at hxy
      obtain ⟨hne, hxyT⟩ := hxy
      by_cases hy : y = 0
      · subst hy
        have hxρ : x ≠ ρ := fun h => hne (by rw [h])
        have hq := hquad x hxyT hxρ
        have hσ : σ (x, 0) = (-ρ - x, 0) := by simp [σ]
        rw [hσ]
        intro h
        have h1 : -ρ - x = x := (Prod.mk.injEq _ _ _ _ ▸ h).1
        apply hD2
        have hρx : ρ = -2 * x := by linear_combination -h1
        rw [hρx] at hq ⊢
        linear_combination 4 * hq
      · have hσ : σ (x, y) = (x, -y) := by simp [σ, hy]
        rw [hσ]
        intro h
        have h1 : -y = y := (Prod.mk.injEq _ _ _ _ ▸ h).2
        apply hy
        have h3 : (2 : F) * y = 0 := by linear_combination -h1
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h h2
        · exact h
  rw [← Finset.card_erase_add_one hρT]
  exact hU.add_one

end LangTrotterTraceEven

theorem solution (A B r : ℤ)
    (hr : r ^ 3 + A * r + B = 0) (p : ℕ)
    (hp : LangTrotterTraceEven.ModelGood A B p) (hp2 : p ≠ 2) :
    Even (LangTrotterTraceEven.trace A B p) := by
  classical
  obtain ⟨hprime, hdisc⟩ := hp
  have : Fact p.Prime := ⟨hprime⟩
  -- the discriminant factors through the root `r`
  have hdiscZ : LangTrotterTraceEven.discriminant A B = -16 * ((3 * r ^ 2 + 4 * A) * (3 * r ^ 2 + A) ^ 2) := by
    have hB : B = -(r ^ 3 + A * r) := by linarith
    rw [hB]; unfold LangTrotterTraceEven.discriminant; ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h')
  have hroot : (r : ZMod p) ^ 3 + (A : ZMod p) * (r : ZMod p) + (B : ZMod p) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hr
    push_cast at this
    exact this
  have hne : (3 * (r : ZMod p) ^ 2 + 4 * (A : ZMod p)) * (3 * (r : ZMod p) ^ 2 + (A : ZMod p)) ^ 2
      ≠ 0 := by
    intro h0
    apply hdisc
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hdiscZ]
    push_cast
    rw [h0, mul_zero]
  have hD2 : 3 * (r : ZMod p) ^ 2 + 4 * (A : ZMod p) ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have hD1 : 3 * (r : ZMod p) ^ 2 + (A : ZMod p) ≠ 0 := fun h => hne (by rw [h]; ring)
  have hodd := LangTrotterTraceEven.odd_card_points h2 (A : ZMod p) (B : ZMod p) (r : ZMod p) hroot hD1 hD2
  have hcard : Nat.card {xy : ZMod p × ZMod p //
      xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)} =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card :=
    Nat.subtype_card _ (fun x => by simp)
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := hprime.eq_two_or_odd'.resolve_left hp2
  unfold LangTrotterTraceEven.trace LangTrotterTraceEven.pointCount
  rw [hcard, hk, hm]
  exact ⟨(m : ℤ) - k, by push_cast; ring⟩
