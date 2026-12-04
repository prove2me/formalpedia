-- Prove2me | solution 1 for LefebvreVariations.hasse_bound_card_le_five
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:31:48.682133+00:00
-- url     : https://prove2.me/submissions/482ba7ca-dbc9-460b-ab07-530369ddb68b

import Mathlib

set_option autoImplicit false

/-- Over `ZMod 5`, a monic-up-to-`4` cubic takes a value that is not a nonzero square, and a value
that is a square. -/
private lemma zmod5_key : ∀ B C D : ZMod 5,
    (∃ x : ZMod 5, ∀ s : ZMod 5, s ≠ 0 → 4*(x*x*x)+B*(x*x)+C*x+D ≠ s*s) ∧
    (∃ x s : ZMod 5, 4*(x*x*x)+B*(x*x)+C*x+D = s*s) := by
  decide

private lemma zmod5_two_ne : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_four_ne : (4 : ZMod 5) ≠ 0 := by decide

/-- At most two `y` solve `y² + c y = f`. -/
private lemma fiber_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (c f : F) :
    (Finset.univ.filter (fun y : F => y ^ 2 + c * y = f)).card ≤ 2 := by
  by_cases h : ∃ y0, y0 ^ 2 + c * y0 = f
  · obtain ⟨y0, hy0⟩ := h
    calc _ ≤ ({y0, -c - y0} : Finset F).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : (y - y0) * (y + y0 + c) = 0 := by linear_combination hy - hy0
          rcases mul_eq_zero.mp this with h1 | h1
          · left; linear_combination h1
          · right; linear_combination h1
      _ ≤ 2 := Finset.card_le_two
  · push Not at h
    have : Finset.univ.filter (fun y : F => y ^ 2 + c * y = f) = ∅ := by
      ext y; simp [h y]
    rw [this]; simp

theorem solution {F : Type*} [Field F] [Finite F] (hF : Nat.card F ≤ 5)
    (E : WeierstrassCurve F) [E.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - Nat.card E.toAffine.Point) ^ 2 ≤ 4 * Nat.card F := by
  classical
  let := Fintype.ofFinite F
  set W := E.toAffine with hW
  -- the fibre over `x`
  let fib : F → ℕ := fun x => (Finset.univ.filter (fun y : F =>
    y ^ 2 + (E.a₁ * x + E.a₃) * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)).card
  have hN : Nat.card W.Point = (∑ x, fib x) + 1 := by
    rw [Nat.card_congr (WeierstrassCurve.Affine.pointEquiv W)]
    change Nat.card (Option _) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y => W.Equation x y)),
      Fintype.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_subtype]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hW,
      WeierstrassCurve.Affine.equation_iff]
    constructor <;> intro h <;> linear_combination h
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hfib : ∀ x, fib x ≤ 2 := fun x => fiber_le_two _ _
  have hsum : ∑ x, fib x ≤ 2 * Fintype.card F := by
    calc ∑ x, fib x ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => hfib x
      _ = 2 * Fintype.card F := by simp [mul_comm]
  rw [hN, hq]
  rcases Nat.lt_or_ge (Fintype.card F) 5 with h4 | h5
  · -- `q ≤ 4`: the trivial bound `#E ≤ 2q + 1` suffices
    have hq4 : Fintype.card F ≤ 4 := Nat.lt_succ_iff.mp h4
    generalize ∑ x, fib x = n at hsum ⊢
    generalize Fintype.card F = q at hsum hq4 ⊢
    have hq4' : (q : ℤ) ≤ 4 := by exact_mod_cast hq4
    have hs : (n : ℤ) ≤ 2 * q := by exact_mod_cast hsum
    push_cast
    nlinarith [mul_nonneg (Int.natCast_nonneg n) (by linarith : (0:ℤ) ≤ 2 * q - n),
      mul_nonneg (Int.natCast_nonneg q) (by linarith : (0:ℤ) ≤ 4 - q)]
  · -- `q = 5`
    have hq5 : Fintype.card F = 5 := le_antisymm (hq ▸ hF) h5
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : CharP F 5 := charP_of_card_eq_prime hq5
    let φ : ZMod 5 →+* F := ZMod.castHom (dvd_refl 5) F
    have φinj : Function.Injective φ := φ.injective
    have φbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φinj, by rw [ZMod.card, hq5]⟩
    have φsurj := φbij.2
    have h2 : (2 : F) ≠ 0 := by
      intro h
      have : φ 2 = φ 0 := by rw [map_ofNat, map_zero]; exact h
      exact absurd (φinj this) zmod5_two_ne
    have h4 : (4 : F) ≠ 0 := by
      intro h
      have : φ 4 = φ 0 := by rw [map_ofNat, map_zero]; exact h
      exact absurd (φinj this) zmod5_four_ne
    obtain ⟨B, hB⟩ := φsurj (4 * E.a₂ + E.a₁ ^ 2)
    obtain ⟨C, hC⟩ := φsurj (4 * E.a₄ + 2 * E.a₁ * E.a₃)
    obtain ⟨D, hD⟩ := φsurj (4 * E.a₆ + E.a₃ ^ 2)
    have hG : ∀ x : ZMod 5, φ (4*(x*x*x)+B*(x*x)+C*x+D) =
        4 * (φ x) ^ 3 + (4 * E.a₂ + E.a₁ ^ 2) * (φ x) ^ 2 + (4 * E.a₄ + 2 * E.a₁ * E.a₃) * φ x
          + (4 * E.a₆ + E.a₃ ^ 2) := by
      intro x
      simp only [map_add, map_mul, hB, hC, hD, map_ofNat]
      ring
    obtain ⟨⟨x0, hx0⟩, ⟨x1, s1, hx1⟩⟩ := zmod5_key B C D
    -- the fibre over `φ x0` has at most one point
    have hfib0 : fib (φ x0) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have key : ∀ y : F, y ^ 2 + (E.a₁ * φ x0 + E.a₃) * y =
          φ x0 ^ 3 + E.a₂ * φ x0 ^ 2 + E.a₄ * φ x0 + E.a₆ → 2 * y + (E.a₁ * φ x0 + E.a₃) = 0 := by
        intro y hy
        by_contra hne
        obtain ⟨s, hs⟩ := φsurj (2 * y + (E.a₁ * φ x0 + E.a₃))
        have hs0 : s ≠ 0 := by rintro rfl; exact hne (by simpa using hs.symm)
        apply hx0 s hs0
        apply φinj
        rw [hG, map_mul, hs]
        linear_combination (-4) * hy
      have ea := key a ha
      have eb := key b hb
      have : (2 : F) * (a - b) = 0 := by linear_combination ea - eb
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    -- the fibre over `φ x1` is nonempty
    have hfib1 : 1 ≤ fib (φ x1) := by
      apply Finset.card_pos.mpr
      obtain ⟨y, hy⟩ : ∃ y : F, 2 * y = φ s1 - (E.a₁ * φ x1 + E.a₃) :=
        ⟨(φ s1 - (E.a₁ * φ x1 + E.a₃)) / 2, by field_simp⟩
      refine ⟨y, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : φ (4*(x1*x1*x1)+B*(x1*x1)+C*x1+D) = φ (s1 * s1) := by rw [hx1]
      rw [hG, map_mul] at hs
      apply mul_left_cancel₀ h4
      linear_combination (2 * y + (E.a₁ * φ x1 + E.a₃) + φ s1) * hy - hs
    have hle : ∑ x, fib x ≤ 9 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (φ x0))]
      have : ∑ x ∈ Finset.univ.erase (φ x0), fib x ≤ ∑ _x ∈ Finset.univ.erase (φ x0), 2 :=
        Finset.sum_le_sum fun x _ => hfib x
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hq5, smul_eq_mul] at this
      omega
    have hge : 1 ≤ ∑ x, fib x :=
      le_trans hfib1 (Finset.single_le_sum (fun x _ => Nat.zero_le (fib x)) (Finset.mem_univ _))
    rw [hq5]
    generalize ∑ x, fib x = n at hle hge ⊢
    have hle' : (n : ℤ) ≤ 9 := by exact_mod_cast hle
    have hge' : (1 : ℤ) ≤ n := by exact_mod_cast hge
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ n - 1) (by linarith : (0:ℤ) ≤ 9 - n)]
