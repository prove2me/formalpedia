-- Prove2me | solution 1 for PvsNP.binary_digit_carry_accepts_exact_convolution_indices
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:44.560684+00:00
-- url     : https://prove2.me/submissions/64a3420d-d4d7-4c58-8a2d-ed8cfa825147

import Mathlib

set_option autoImplicit false

namespace PvsNP.BinaryCarryConvolution

def bit (b : Bool) : ℕ := if b then 1 else 0

def value : List Bool → ℕ
  | [] => 0
  | b :: tail => bit b + 2 * value tail

def check : Bool → List Bool → List Bool → List Bool → Bool
  | carry, [], [], [] => !carry
  | carry, a :: x, b :: y, c :: z =>
      let sum := bit a + bit b + bit carry
      (sum % 2 == bit c) && check (decide (2 ≤ sum)) x y z
  | _, _, _, _ => false

/-- The least-significant-first carry checker accepts exactly ordinary
addition on equal-length words, with no final overflow. -/
theorem check_iff (x y z : List Bool) (hx : x.length = z.length)
    (hy : y.length = z.length) (carry : Bool) :
    check carry x y z = true ↔ value x + value y + bit carry = value z := by
  induction z generalizing x y carry with
  | nil =>
      have ex : x = [] := List.length_eq_zero_iff.mp (by simpa using hx)
      have ey : y = [] := List.length_eq_zero_iff.mp (by simpa using hy)
      subst x
      subst y
      cases carry <;> decide
  | cons c z ih =>
      rcases x with _ | ⟨a, x⟩
      · simp at hx
      rcases y with _ | ⟨b, y⟩
      · simp at hy
      have xlen : x.length = z.length := by simpa using hx
      have ylen : y.length = z.length := by simpa using hy
      simp only [check, Bool.and_eq_true, beq_iff_eq, ih x y xlen ylen, value]
      cases a <;> cases b <;> cases c <;> cases carry <;> simp [bit] <;> omega

/-- Fixed-length binary words give an injective unsigned address code. -/
theorem value_injective_at_length (x y : List Bool) (len : x.length = y.length)
    (equal : value x = value y) : x = y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using len.symm)).symm
  | cons a x ih =>
      rcases y with _ | ⟨b, y⟩
      · simp at len
      have tailLen : x.length = y.length := by simpa using len
      have bits : a = b := by
        cases a <;> cases b <;> simp [value, bit] at equal ⊢ <;> omega
      subst b
      have tailEq : value x = value y := by
        simp only [value] at equal
        omega
      exact congrArg (List.cons a) (ih y tailLen tailEq)

/-- Requiring the carry check in a sum of products gives precisely the
ordinary zero-overflow Cauchy coefficient, with multiplicities preserved. -/
theorem carry_fiber_sum {R : Type*} [CommSemiring R] (n : ℕ)
    (address : List Bool) (fixed : address.length = n)
    (left right : Finset {word : List Bool // word.length = n})
    (u v : {word : List Bool // word.length = n} → R) :
    ∑ pair ∈ (left ×ˢ right).filter
        (fun pair => check false pair.1.val pair.2.val address = true),
      u pair.1 * v pair.2 =
    ∑ pair ∈ (left ×ˢ right).filter
        (fun pair => value pair.1.val + value pair.2.val = value address),
      u pair.1 * v pair.2 := by
  classical
  congr 1
  ext pair
  simp only [Finset.mem_filter]
  rw [check_iff pair.1.val pair.2.val address
    (pair.1.property.trans fixed.symm) (pair.2.property.trans fixed.symm)]
  simp [bit]

end PvsNP.BinaryCarryConvolution

theorem solution (left right target : List Bool) (leftLength : left.length = target.length)
    (rightLength : right.length = target.length) :
    let digit := fun b : Bool => if b then (1 : ℕ) else 0
    let value := fun word : List Bool => word.foldr (fun b n => digit b + 2 * n) 0
    let layer := fun (abc : Bool × Bool × Bool) (resume : Bool → Bool) (carry : Bool) =>
      let n := digit abc.1 + digit abc.2.1 + digit carry
      (n % 2 == digit abc.2.2) && resume (decide (2 ≤ n))
    (((left.zip (right.zip target)).foldr layer (fun carry => !carry)) false = true) ↔
      value left + value right = value target := by
  let digit := PvsNP.BinaryCarryConvolution.bit
  let layer := fun (abc : Bool × Bool × Bool) (resume : Bool → Bool) (carry : Bool) =>
    let n := digit abc.1 + digit abc.2.1 + digit carry
    (n % 2 == digit abc.2.2) && resume (decide (2 ≤ n))
  have enc (word : List Bool) : word.foldr (fun b n => digit b + 2 * n) 0 =
      PvsNP.BinaryCarryConvolution.value word := by
    induction word with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.foldr_cons, ih, digit, PvsNP.BinaryCarryConvolution.value]
  have replay (x y z : List Bool) (xl : x.length = z.length) (yl : y.length = z.length)
      (carry : Bool) : ((x.zip (y.zip z)).foldr layer (fun c => !c)) carry =
        PvsNP.BinaryCarryConvolution.check carry x y z := by
    induction z generalizing x y carry with
    | nil =>
      have xe : x = [] := List.length_eq_zero_iff.mp (by simpa using xl)
      have ye : y = [] := List.length_eq_zero_iff.mp (by simpa using yl)
      subst x
      subst y
      rfl
    | cons c z ih =>
      rcases x with _ | ⟨a, x⟩
      · simp at xl
      rcases y with _ | ⟨b, y⟩
      · simp at yl
      have tx : x.length = z.length := by simpa using xl
      have ty : y.length = z.length := by simpa using yl
      simp only [List.zip_cons_cons, List.foldr_cons, layer, digit, PvsNP.BinaryCarryConvolution.check,
        ih x y tx ty]
  change (((left.zip (right.zip target)).foldr layer (fun carry => !carry)) false = true) ↔
    left.foldr (fun b n => digit b + 2 * n) 0 + right.foldr (fun b n => digit b + 2 * n) 0 =
      target.foldr (fun b n => digit b + 2 * n) 0
  rw [replay left right target leftLength rightLength false, enc, enc, enc]
  simpa [PvsNP.BinaryCarryConvolution.bit] using
    PvsNP.BinaryCarryConvolution.check_iff left right target leftLength rightLength false
