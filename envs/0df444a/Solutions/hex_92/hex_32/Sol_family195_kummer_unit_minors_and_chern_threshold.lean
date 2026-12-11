-- Prove2me | solution 1 for family195_kummer_unit_minors_and_chern_threshold
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T15:02:02.010268+00:00
-- url     : https://prove2.me/submissions/8bc2e0eb-c41b-438b-9b12-b3429fc50043

import Mathlib
open scoped BigOperators


set_option autoImplicit false

namespace Family195

/-- The six lines of the complete quadrangle, indexed by their endpoints. -/
def edges : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def incident (e : Fin 6) (v : Fin 4) : Bool :=
  (edges e).1 == v || (edges e).2 == v

abbrev Branch := Fin 6 ⊕ Fin 4

/-- Distinct lines meet after the blowup precisely when they have no common endpoint.
The exceptional branch at a point meets the three lines through that point. -/
def meets : Branch → Branch → Bool
  | .inl e, .inl f => !(incident e (edges f).1 || incident e (edges f).2)
  | .inl e, .inr v => incident e v
  | .inr v, .inl e => incident e v
  | .inr _, .inr _ => false

def order : Branch → Fin 6 → ℤ
  | .inl e, f => if e = f then 1 else 0
  | .inr v, f => if incident f v then 1 else 0

/-- Each non-omitted coordinate is the valuation of the corresponding line ratio.
The omitted coordinate is an extra zero. -/
def valuation (omitted : Fin 6) (branch : Branch) (coordinate : Fin 6) : ℤ :=
  order branch coordinate - order branch omitted

def determinant (d : Fin 6) (p q : Branch) (i j : Fin 6) : ℤ :=
  valuation d p i * valuation d q j - valuation d p j * valuation d q i

abbrev HasUnitMinor (d : Fin 6) (p q : Branch) : Prop :=
  ∃ i j : Fin 6, i ≠ d ∧ j ≠ d ∧
    (determinant d p q i j = 1 ∨ determinant d p q i j = -1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem node_has_unit_minor : ∀ (d : Fin 6) (p q : Branch),
    meets p q = true → HasUnitMinor d p q := by decide +kernel

/-- The unit minor proves independence after reducing modulo any modulus, or
over any other commutative coefficient ring. -/
theorem node_independence (d : Fin 6) (p q : Branch) (hm : meets p q = true)
    (R : Type*) [CommRing R] (a b : R)
    (h : ∀ i : Fin 6, a * (valuation d p i : R) + b * (valuation d q i : R) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨i, j, _, _, hdet⟩ := node_has_unit_minor d p q hm
  let x := (valuation d p i : R)
  let y := (valuation d q i : R)
  let z := (valuation d p j : R)
  let w := (valuation d q j : R)
  have hi : a * x + b * y = 0 := h i
  have hj : a * z + b * w = 0 := h j
  have ha : a * (x * w - z * y) = 0 := by linear_combination w * hi - y * hj
  have hb : b * (x * w - z * y) = 0 := by linear_combination x * hj - z * hi
  have hcast : x * w - z * y = (determinant d p q i j : R) := by
    simp only [determinant, Int.cast_sub, Int.cast_mul, x, y, z, w]
  rw [hcast] at ha hb
  rcases hdet with hp | hn
  · simpa [hp] using And.intro ha hb
  · simpa [hn] using And.intro ha hb

end Family195


set_option autoImplicit false

namespace Family195

/-- The ramification and Euler-characteristic formulas give these differences. -/
theorem chern_differences (n : ℚ) (hn : 0 < n) :
    let d := n ^ 5
    let k2 := 5 * d * (1 - 2 / n) ^ 2
    let c2 := d * (2 - 10 / n + 15 / n ^ 2)
    let h2 := 5 * d / n ^ 2
    k2 - 2 * c2 = n ^ 3 * (n ^ 2 - 10) ∧
    k2 - 2 * c2 - 6 * h2 = n ^ 3 * (n ^ 2 - 40) ∧
    3 * c2 - k2 = n ^ 3 * (n - 5) ^ 2 := by
  dsimp
  have hn0 : n ≠ 0 := ne_of_gt hn
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem obstruction_threshold (n : ℕ) (hn : 0 < n) :
    0 < (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 40) ↔ 7 ≤ n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [mul_pos_iff_of_pos_left (pow_pos hnq _)]
  constructor
  · intro h
    by_contra! h'
    have h6 : (n : ℚ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    have hsq := (sq_le_sq₀ hnq.le (by norm_num : (0 : ℚ) ≤ 6)).2 h6
    linarith
  · intro h
    have h7 : (7 : ℚ) ≤ n := by exact_mod_cast h
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℚ) ≤ 7) hnq.le).2 h7
    linarith

end Family195

theorem solution :
    let edges : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    let incident := fun (e : Fin 6) (v : Fin 4) => (edges e).1 == v || (edges e).2 == v
    let meets := fun (p q : Fin 6 ⊕ Fin 4) =>
      match p, q with
      | .inl e, .inl f => !(incident e (edges f).1 || incident e (edges f).2)
      | .inl e, .inr v => incident e v
      | .inr v, .inl e => incident e v
      | .inr _, .inr _ => false
    let order : (Fin 6 ⊕ Fin 4) → Fin 6 → ℤ := fun p f =>
      match p, f with
      | .inl e, f => if e = f then 1 else 0
      | .inr v, f => if incident f v then 1 else 0
    let val := fun d p i => order p i - order p d
    (∀ d p q, meets p q = true →
      (∃ i j : Fin 6, i ≠ d ∧ j ≠ d ∧
        let det := val d p i * val d q j - val d p j * val d q i
        det = 1 ∨ det = -1) ∧
      ∀ (R : Type) [CommRing R] (a b : R),
        (∀ i : Fin 6, a * (val d p i : R) + b * (val d q i : R) = 0) → a = 0 ∧ b = 0) ∧
    (∀ n : ℚ, 0 < n →
      let d := n ^ 5
      let k2 := 5 * d * (1 - 2 / n) ^ 2
      let c2 := d * (2 - 10 / n + 15 / n ^ 2)
      let h2 := 5 * d / n ^ 2
      k2 - 2 * c2 = n ^ 3 * (n ^ 2 - 10) ∧
      k2 - 2 * c2 - 6 * h2 = n ^ 3 * (n ^ 2 - 40) ∧
      3 * c2 - k2 = n ^ 3 * (n - 5) ^ 2) ∧
    (∀ n : ℕ, 0 < n → (0 < (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 40) ↔ 7 ≤ n)) := by
  exact ⟨fun d p q h => ⟨Family195.node_has_unit_minor d p q h,
    fun R _ a b hab => Family195.node_independence d p q h R a b hab⟩,
    Family195.chern_differences, Family195.obstruction_threshold⟩
