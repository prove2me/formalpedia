-- Prove2me | solution 1 for HalleyGeometry.cayley_iterate_and_card_poles_split
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T12:54:15.531536+00:00
-- url     : https://prove2.me/submissions/7a8b213e-e6dc-428d-a9de-7fb7fa617c89

import Mathlib

/-!
# Homogeneous Halley iteration

The Halley map for the quadratic polynomial `X² + 1` becomes coordinatewise
cubing after a change to Cayley coordinates.
-/

namespace HalleyGeometry

variable {F : Type*} [Field F]

/-- Homogeneous coordinates for Halley iteration on `X² + 1`. -/
private def halley (x : F × F) : F × F :=
  (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))

/-- The change of homogeneous coordinates over a field with a square root of `-1`. -/
private def cayley (i : F) (x : F × F) : F × F := (x.1 - i * x.2, x.1 + i * x.2)

/-- This Cayley change of coordinates intertwines Halley iteration with cubing. -/
private theorem cayley_halley (i : F) (hi : i ^ 2 = -1) (x : F × F) :
    cayley i (halley x) = ((cayley i x).1 ^ 3, (cayley i x).2 ^ 3) := by
  apply Prod.ext
  · change x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2) - i * (x.2 * (3 * x.1 ^ 2 - x.2 ^ 2)) =
      (x.1 - i * x.2) ^ 3
    linear_combination
      (-(3 : F) * x.1 * x.2 ^ 2 + i * x.2 ^ 3) * hi
  · change x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2) + i * (x.2 * (3 * x.1 ^ 2 - x.2 ^ 2)) =
      (x.1 + i * x.2) ^ 3
    linear_combination (-(3 : F) * x.1 * x.2 ^ 2 - i * x.2 ^ 3) * hi

/-- At depth `k`, the two Cayley coordinates have each been raised to `3 ^ k`. -/
private theorem cayley_halley_iterate (i : F) (hi : i ^ 2 = -1) (k : ℕ) (x : F × F) :
    cayley i (halley^[k] x) =
      ((cayley i x).1 ^ (3 ^ k), (cayley i x).2 ^ (3 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cayley_halley i hi, ih]
    apply Prod.ext <;> simp only [pow_succ (3 : ℕ), pow_mul]

private theorem cayley_eq_zero (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (x : F × F) (hminus : x.1 - i * x.2 = 0) (hplus : x.1 + i * x.2 = 0) :
    x = (0, 0) := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hy : (2 : F) * i * x.2 = 0 := by linear_combination hplus - hminus
  have hy₀ : x.2 = 0 := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h₂ hi₀)
  exact Prod.ext (by simpa [hy₀] using hminus) hy₀

/-- All iterates preserve the nonzero homogeneous representatives. -/
private theorem halley_iterate_ne_zero (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (k : ℕ) (x : F × F) (hx : x ≠ (0, 0)) :
    halley^[k] x ≠ (0, 0) := by
  intro h
  have hp := cayley_halley_iterate i hi k x
  rw [h] at hp
  have hminus : (x.1 - i * x.2) ^ (3 ^ k) = 0 := by
    simpa [cayley] using (congrArg Prod.fst hp).symm
  have hplus : (x.1 + i * x.2) ^ (3 ^ k) = 0 := by
    simpa [cayley] using (congrArg Prod.snd hp).symm
  exact hx (cayley_eq_zero i hi h₂ x (eq_zero_of_pow_eq_zero hminus) (eq_zero_of_pow_eq_zero hplus))

/-- The pole equation for the `k`th projective iterate in the original coordinates. -/
private theorem halley_iterate_snd_eq_zero_iff (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (k : ℕ) (x : F × F) :
    (halley^[k] x).2 = 0 ↔ (x.1 - i * x.2) ^ (3 ^ k) = (x.1 + i * x.2) ^ (3 ^ k) := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hp := cayley_halley_iterate i hi k x
  have hminus := congrArg Prod.fst hp
  have hplus := congrArg Prod.snd hp
  simp only [cayley] at hminus hplus
  rw [← hminus, ← hplus]
  constructor
  · intro h
    simp [h]
  · intro h
    have hy : (2 : F) * i * (halley^[k] x).2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h₂ hi₀)

/-- The standard projective-line representative, with `none` for infinity. -/
private def representative : Option F → F × F
  | none => (1, 0)
  | some a => (a, 1)

private theorem representative_ne_zero (x : Option F) : representative x ≠ (0, 0) := by
  cases x <;> simp [representative]

/-- The pole set of the projective map at depth `k`. -/
private def Poles (F : Type*) [Field F] (k : ℕ) :=
  {x : Option F // (halley^[k] (representative x)).2 = 0}

private theorem unique_projective_coordinate
    (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (t : F) :
    ∃! x : Option F, (cayley i (representative x)).1 = t * (cayley i (representative x)).2 := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  by_cases ht : t = 1
  · subst t
    refine ⟨none, by simp [cayley, representative], ?_⟩
    intro x hx
    cases x with
    | none => rfl
    | some a =>
      simp only [cayley, representative, mul_one, one_mul] at hx
      have hi₂ : (2 : F) * i = 0 := by linear_combination -hx
      exact ((mul_ne_zero h₂ hi₀) hi₂).elim
  · have hdiv : 1 - t ≠ 0 := sub_ne_zero.mpr (fun h => ht h.symm)
    refine ⟨some (i * (1 + t) / (1 - t)), ?_, ?_⟩
    · simp only [cayley, representative, mul_one]
      field_simp
      ring
    · intro x hx
      cases x with
      | none =>
        simp only [cayley, representative, mul_zero, sub_zero, add_zero, mul_one] at hx
        exact (ht hx.symm).elim
      | some a =>
        simp only [cayley, representative, mul_one] at hx
        congr 1
        apply (eq_div_iff hdiv).mpr
        linear_combination hx

private theorem cayley_pole_snd_ne_zero (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) (x : Poles F k) :
    (cayley i (representative x.val)).2 ≠ 0 := by
  have hp := (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x.val)).mp x.property
  change (cayley i (representative x.val)).1 ^ (3 ^ k) =
    (cayley i (representative x.val)).2 ^ (3 ^ k) at hp
  intro hzero
  rw [hzero, zero_pow (by positivity : (3 ^ k : ℕ) ≠ 0)] at hp
  exact representative_ne_zero x.val
    (cayley_eq_zero i hi h₂ _ (eq_zero_of_pow_eq_zero hp) hzero)

private theorem pow_div_eq_one_at_pole (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) (x : Poles F k) :
    ((cayley i (representative x.val)).1 / (cayley i (representative x.val)).2) ^ (3 ^ k) = 1 := by
  have hp := (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x.val)).mp x.property
  change (cayley i (representative x.val)).1 ^ (3 ^ k) =
    (cayley i (representative x.val)).2 ^ (3 ^ k) at hp
  rw [div_pow, hp, div_self (pow_ne_zero _ (cayley_pole_snd_ne_zero i hi h₂ k x))]

/-- The Cayley ratio identifies projective poles with the corresponding torsion subgroup. -/
private noncomputable def poleEquivTorsion (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    Poles F k ≃ (powMonoidHom (3 ^ k) : Fˣ →* Fˣ).ker := by
  classical
  let ratio (x : Poles F k) : F :=
    (cayley i (representative x.val)).1 / (cayley i (representative x.val)).2
  let f (x : Poles F k) : (powMonoidHom (3 ^ k) : Fˣ →* Fˣ).ker :=
    ⟨Units.mk0 (ratio x) (by
      intro hz
      have h := pow_div_eq_one_at_pole i hi h₂ k x
      change ratio x ^ (3 ^ k) = 1 at h
      rw [hz, zero_pow (by positivity : (3 ^ k : ℕ) ≠ 0)] at h
      exact zero_ne_one h),
      by
        change (Units.mk0 (ratio x) _) ^ (3 ^ k) = 1
        apply Units.ext
        simpa using pow_div_eq_one_at_pole i hi h₂ k x⟩
  have hf (x : Poles F k) : ((f x).val : F) = ratio x := rfl
  have hline (x : Poles F k) :
      (cayley i (representative x.val)).1 =
        ratio x * (cayley i (representative x.val)).2 :=
    (div_eq_iff (cayley_pole_snd_ne_zero i hi h₂ k x)).mp rfl
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    have hratio : ratio x = ratio y := by rw [← hf, ← hf, hxy]
    obtain ⟨z, _, hz⟩ := unique_projective_coordinate i hi h₂ (ratio y)
    apply Subtype.ext
    exact (hz _ (hratio ▸ hline x)).trans (hz _ (hline y)).symm
  · intro t
    obtain ⟨x, hx, _⟩ := unique_projective_coordinate i hi h₂ (t.val : F)
    have ht : (t.val : F) ^ (3 ^ k) = 1 := by
      simpa using congrArg (fun a : Fˣ => (a : F)) (show t.val ^ (3 ^ k) = 1 from t.property)
    have hpow : (cayley i (representative x)).1 ^ (3 ^ k) =
        (cayley i (representative x)).2 ^ (3 ^ k) := by
      rw [hx, mul_pow, ht, one_mul]
    let xp : Poles F k :=
      ⟨x, (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x)).mpr hpow⟩
    refine ⟨xp, Subtype.ext (Units.ext ?_)⟩
    rw [hf]
    exact (div_eq_iff (cayley_pole_snd_ne_zero i hi h₂ k xp)).mpr hx

/-- Over a finite field containing a square root of `-1`, there are exactly
`gcd (3 ^ k) (card F - 1)` projective poles at depth `k`. -/
private theorem card_poles_split [Finite F] (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    Nat.card (Poles F k) = Nat.gcd (3 ^ k) (Nat.card F - 1) := by
  rw [Nat.card_congr (poleEquivTorsion i hi h₂ k), IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]
  rw [Nat.card_units]

end HalleyGeometry

theorem solution {F : Type*} [Field F] [Finite F]
    (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    let halley : F × F → F × F := fun x =>
      (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))
    let cayley : F × F → F × F := fun x => (x.1 - i * x.2, x.1 + i * x.2)
    let representative : Option F → F × F := fun x =>
      match x with | none => (1, 0) | some a => (a, 1)
    (∀ x : F × F, cayley (halley^[k] x) =
      ((cayley x).1 ^ (3 ^ k), (cayley x).2 ^ (3 ^ k))) ∧
    Nat.card {x : Option F // (halley^[k] (representative x)).2 = 0} =
      Nat.gcd (3 ^ k) (Nat.card F - 1) := by
  exact ⟨HalleyGeometry.cayley_halley_iterate i hi k, HalleyGeometry.card_poles_split i hi h₂ k⟩
