-- Prove2me | solution 1 for FiniteMagmaE677.t223_affine_uniform_QA
-- status  : ACCEPTED   (prove)
-- author  : @omegaestable
-- created : 2026-11-29T04:24:08.986203+00:00
-- url     : https://prove2.me/submissions/8d26eee6-332f-4a71-8e5c-6e2570353a91

import Definitions.hex_28.hex_99.Def_E677TheoremSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

structure T223AffineCoeff (R : Type*) where
  first : R
  slope : R
  constant : R

@[ext] theorem T223AffineCoeff.ext {R : Type*} {x y : T223AffineCoeff R}
    (hfirst : x.first = y.first) (hslope : x.slope = y.slope)
    (hconstant : x.constant = y.constant) : x = y := by
  cases x
  cases y
  simp_all

def T223CoefficientAt
    (p : ℕ) (a b c : ZMod 7 → ZMod p) (u : ZMod 7) :
    T223AffineCoeff (ZMod p) :=
  ⟨a (4 * u + 1), b (4 * u + 1), c (4 * u + 1)⟩

def T223Phi {p : ℕ} [Fact p.Prime]
    (X Y : T223AffineCoeff (ZMod p)) : T223AffineCoeff (ZMod p) :=
  ⟨(1 - Y.first * X.slope) / (X.slope ^ 2 * Y.slope),
   X.first * (Y.first * X.slope - X.slope - 1) / (X.slope ^ 2 * Y.slope),
   (Y.first * X.constant * X.slope - (1 + X.slope) * X.constant -
      X.slope ^ 2 * Y.constant) / (X.slope ^ 2 * Y.slope)⟩

theorem T223_seed_equations
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    a 0 * b 0 * (1 + (b 0) ^ 2) = 1 ∧
    a 0 + (a 0) ^ 2 * (b 0) ^ 2 + (b 0) ^ 3 = 0 ∧
    c 0 * (a 0 * (b 0) ^ 2 + (b 0) ^ 2 + b 0 + 1) = 0 := by
  let aa := a 0
  let bb := b 0
  let cc := c 0
  let P : ZMod p → ZMod p → ZMod p := fun i j => aa * i + bb * j + cc
  let E : ZMod p → ZMod p → ZMod p := fun i j =>
    P j (P i (P (P j i) j))
  have hz21 : (21 : ZMod 7) = 0 :=
    (ZMod.natCast_eq_zero_iff 21 7).2 (by norm_num)
  have hz105 : (105 : ZMod 7) = 0 :=
    (ZMod.natCast_eq_zero_iff 105 7).2 (by norm_num)
  have h00 : 0 = E 0 0 := by
    have h' := h (0, 5) (0, 5)
    norm_num [E677TheoremSeries.T223Operation,
      E677TheoremSeries.T223QuotientOp] at h'
    simpa [E, P, aa, bb, cc, hz21, hz105] using h'.1
  have h10 : 1 = E 1 0 := by
    have h' := h (1, 5) (0, 5)
    norm_num [E677TheoremSeries.T223Operation,
      E677TheoremSeries.T223QuotientOp] at h'
    simpa [E, P, aa, bb, cc, hz21, hz105] using h'.1
  have h01 : 0 = E 0 1 := by
    have h' := h (0, 5) (1, 5)
    norm_num [E677TheoremSeries.T223Operation,
      E677TheoremSeries.T223QuotientOp] at h'
    simpa [E, P, aa, bb, cc, hz21, hz105] using h'.1
  have hmul : aa * bb * (1 + bb ^ 2) = 1 := by
    calc
      aa * bb * (1 + bb ^ 2) = E 1 0 - E 0 0 := by dsimp [E, P]; ring
      _ = 1 - 0 := by rw [← h10, ← h00]
      _ = 1 := by ring
  have hcoef : aa + aa ^ 2 * bb ^ 2 + bb ^ 3 = 0 := by
    calc
      aa + aa ^ 2 * bb ^ 2 + bb ^ 3 = E 0 1 - E 0 0 := by dsimp [E, P]; ring
      _ = 0 - 0 := by rw [← h01, ← h00]
      _ = 0 := by ring
  have hconst : cc * (aa * bb ^ 2 + bb ^ 2 + bb + 1) = 0 := by
    calc
      cc * (aa * bb ^ 2 + bb ^ 2 + bb + 1) = E 0 0 := by dsimp [E, P]; ring
      _ = 0 := h00.symm
  exact ⟨hmul, hcoef, hconst⟩

theorem T223_seed_polynomial
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    (b 0) ^ 8 + 2 * (b 0) ^ 6 + (b 0) ^ 4 + (b 0) ^ 2 + b 0 + 1 = 0 ∧
    a 0 = -(b 0) ^ 7 + (b 0) ^ 6 - 2 * (b 0) ^ 5 + (b 0) ^ 4 - (b 0) ^ 3 - b 0 := by
  let aa := a 0
  let bb := b 0
  let d := bb * (1 + bb ^ 2)
  let P := bb ^ 8 + 2 * bb ^ 6 + bb ^ 4 + bb ^ 2 + bb + 1
  let A := -bb ^ 7 + bb ^ 6 - 2 * bb ^ 5 + bb ^ 4 - bb ^ 3 - bb
  have hs := T223_seed_equations p a b c h
  have h1 : aa * bb * (1 + bb ^ 2) = 1 := by simpa [aa, bb] using hs.1
  have h2 : aa + aa ^ 2 * bb ^ 2 + bb ^ 3 = 0 := by simpa [aa, bb] using hs.2.1
  have hb0 : bb ≠ 0 := by simpa [bb] using hb 0
  have h1a : aa * (aa * bb * (1 + bb ^ 2)) = aa := by
    simpa using congrArg (fun z : ZMod p => aa * z) h1
  have h2b : bb * (aa + aa ^ 2 * bb ^ 2 + bb ^ 3) = 0 := by rw [h2]; simp
  have h4 : bb ^ 4 = aa * (aa * bb - bb - 1) := by
    linear_combination h2b - h1a
  have hd : aa * d = 1 := by simpa [d, mul_assoc] using h1
  have h4d : bb ^ 4 * d ^ 2 = bb - (bb + 1) * d := by
    rw [h4]
    calc
      aa * (aa * bb - bb - 1) * d ^ 2 = bb * (aa * d) ^ 2 - (bb + 1) * (aa * d) * d := by ring
      _ = bb - (bb + 1) * d := by rw [hd]; ring
  have hpoly1 : bb ^ 4 * d ^ 2 - bb + (bb + 1) * d = bb ^ 2 * P := by
    dsimp [P, d]
    ring
  have hPmul : bb ^ 2 * P = 0 := by
    calc
      bb ^ 2 * P = bb ^ 4 * d ^ 2 - bb + (bb + 1) * d := hpoly1.symm
      _ = 0 := by rw [h4d]; ring
  have hP : P = 0 := (mul_eq_zero.mp hPmul).resolve_left (pow_ne_zero 2 hb0)
  have hpoly2 : d * A - 1 = (-bb ^ 2 + bb - 1) * P := by
    dsimp [P, A, d]
    ring
  have hdA : d * A = 1 := by
    have h := hpoly2
    rw [hP, mul_zero] at h
    exact sub_eq_zero.mp h
  have hA : aa = A := by
    calc
      aa = aa * (d * A) := by rw [hdA]; ring
      _ = (aa * d) * A := by ring
      _ = 1 * A := by rw [hd]
      _ = A := by ring
  exact ⟨by simpa [P, bb] using hP, by simpa [A, aa, bb] using hA⟩

theorem T223_recurrence
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    ∀ u v : ZMod 7,
      T223CoefficientAt p a b c (E677TheoremSeries.T223QuotientOp v u) =
        T223Phi (T223CoefficientAt p a b c v) (T223CoefficientAt p a b c u) := by
  intro u v
  let row (q : ZMod 7) (i j : ZMod p) : ZMod p :=
    a (4 * q + 1) * i + b (4 * q + 1) * j + c (4 * q + 1)
  let R : ZMod p → ZMod p → ZMod p := fun i j =>
    row v j (row u i (row (E677TheoremSeries.T223QuotientOp v u) (row v j i) j))
  have hrow (i j : ZMod p) : i = R i j := by
    have hfirst := congrArg Prod.fst (h (i, u) (j, v))
    simpa [R, row, E677TheoremSeries.T223Operation] using hfirst
  have h00 : 0 = R 0 0 := hrow 0 0
  have h10 : 1 = R 1 0 := hrow 1 0
  have h01 : 0 = R 0 1 := hrow 0 1
  let X := T223CoefficientAt p a b c v
  let Y := T223CoefficientAt p a b c u
  let Z := T223CoefficientAt p a b c (E677TheoremSeries.T223QuotientOp v u)
  let α := X.first
  let β := X.slope
  let γ := X.constant
  let α' := Y.first
  let β' := Y.slope
  let γ' := Y.constant
  let A := Z.first
  let B := Z.slope
  let C := Z.constant
  have hAeq : β ^ 2 * β' * A = 1 - α' * β := by
    calc
      β ^ 2 * β' * A = (R 1 0 - R 0 0) - β * α' := by
        dsimp [R, row, X, Y, Z, α, β, γ, α', β', γ', A, B, C,
          T223CoefficientAt]
        ring
      _ = (1 - 0) - β * α' := by rw [← h10, ← h00]
      _ = 1 - α' * β := by ring
  have hJ : α + β * β' * (A * α + B) = 0 := by
    calc
      α + β * β' * (A * α + B) = R 0 1 - R 0 0 := by
        dsimp [R, row, X, Y, Z, α, β, γ, α', β', γ', A, B, C,
          T223CoefficientAt]
        ring
      _ = 0 - 0 := by rw [← h01, ← h00]
      _ = 0 := by ring
  have hK : β * β' * (A * γ + C) + β * γ' + γ = 0 := by
    calc
      β * β' * (A * γ + C) + β * γ' + γ = R 0 0 := by
        dsimp [R, row, X, Y, Z, α, β, γ, α', β', γ', A, B, C,
          T223CoefficientAt]
        ring
      _ = 0 := h00.symm
  have hJmul : β * α + β ^ 2 * β' * A * α + β ^ 2 * β' * B = 0 := by
    calc
      β * α + β ^ 2 * β' * A * α + β ^ 2 * β' * B =
          β * (α + β * β' * (A * α + B)) := by ring
      _ = 0 := by rw [hJ]; ring
  have hBeq : β ^ 2 * β' * B = α * (α' * β - β - 1) := by
    calc
      β ^ 2 * β' * B = -(β * α + β ^ 2 * β' * A * α) := by
        linear_combination hJmul
      _ = α * (α' * β - β - 1) := by rw [hAeq]; ring
  have hKmul : β ^ 2 * β' * A * γ + β ^ 2 * β' * C +
      β ^ 2 * γ' + β * γ = 0 := by
    calc
      β ^ 2 * β' * A * γ + β ^ 2 * β' * C + β ^ 2 * γ' + β * γ =
          β * (β * β' * (A * γ + C) + β * γ' + γ) := by ring
      _ = 0 := by rw [hK]; ring
  have hCeq : β ^ 2 * β' * C = α' * β * γ - (1 + β) * γ - β ^ 2 * γ' := by
    calc
      β ^ 2 * β' * C = -(β ^ 2 * β' * A * γ + β ^ 2 * γ' + β * γ) := by
        linear_combination hKmul
      _ = α' * β * γ - (1 + β) * γ - β ^ 2 * γ' := by rw [hAeq]; ring
  have hβ : β ≠ 0 := by simpa [X, β, T223CoefficientAt] using hb (4 * v + 1)
  have hβ' : β' ≠ 0 := by simpa [Y, β', T223CoefficientAt] using hb (4 * u + 1)
  have hden : β ^ 2 * β' ≠ 0 := mul_ne_zero (pow_ne_zero 2 hβ) hβ'
  have hA : A = (1 - α' * β) / (β ^ 2 * β') := by
    apply (eq_div_iff hden).2
    calc
      A * (β ^ 2 * β') = β ^ 2 * β' * A := by ring
      _ = 1 - α' * β := hAeq
  have hB : B = α * (α' * β - β - 1) / (β ^ 2 * β') := by
    apply (eq_div_iff hden).2
    calc
      B * (β ^ 2 * β') = β ^ 2 * β' * B := by ring
      _ = α * (α' * β - β - 1) := hBeq
  have hC : C = (α' * γ * β - (1 + β) * γ - β ^ 2 * γ') /
        (β ^ 2 * β') := by
    apply (eq_div_iff hden).2
    calc
      C * (β ^ 2 * β') = β ^ 2 * β' * C := by ring
      _ = α' * β * γ - (1 + β) * γ - β ^ 2 * γ' := hCeq
      _ = α' * γ * β - (1 + β) * γ - β ^ 2 * γ' := by ring
  apply T223AffineCoeff.ext
  · simpa [X, Y, Z, T223CoefficientAt, T223Phi, α, β, γ, α', β', γ', A, B, C] using hA
  · simpa [X, Y, Z, T223CoefficientAt, T223Phi, α, β, γ, α', β', γ', A, B, C] using hB
  · simpa [X, Y, Z, T223CoefficientAt, T223Phi, α, β, γ, α', β', γ', A, B, C] using hC

theorem T223_fixed_row_slope
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    ∀ u : ZMod 7,
      a (4 * u + 1) * b 0 * (b 0 * b (4 * u + 1) + 1) = 1 ∧
      (b (4 * u + 1)) ^ 2 * (b 0) ^ 2 * (b (4 * u + 1)) +
        (b 0) * (b (4 * u + 1)) ^ 2 +
        (a 0) * ((b 0) + 1) * b (4 * u + 1) + a 0 = 0 := by
  intro u
  let a₀ := a 0
  let b₀ := b 0
  let aₛ := a (4 * u + 1)
  let bₛ := b (4 * u + 1)
  have hb₀ : b₀ ≠ 0 := by simpa [b₀] using hb 0
  have hbₛ : bₛ ≠ 0 := by simpa [bₛ] using hb (4 * u + 1)
  have h21 : (21 : ZMod 7) = 0 :=
    (ZMod.natCast_eq_zero_iff 21 7).2 (by norm_num)
  have hq : E677TheoremSeries.T223QuotientOp 5 u = u := by
    dsimp [E677TheoremSeries.T223QuotientOp]
    calc
      u + 4 * 5 + 1 = u + 21 := by ring
      _ = u := by rw [h21]; simp
  have hτ₅ : (4 * (5 : ZMod 7) + 1) = 0 := by
    convert h21 using 1 <;> norm_num
  have hrel : T223CoefficientAt p a b c u =
      T223Phi (T223CoefficientAt p a b c 5) (T223CoefficientAt p a b c u) := by
    have hrec := T223_recurrence p a b c hb h u 5
    rw [hq] at hrec
    simpa [T223CoefficientAt, hτ₅] using hrec
  have hfirst : aₛ = (1 - aₛ * b₀) / (b₀ ^ 2 * bₛ) := by
    simpa [a₀, b₀, aₛ, bₛ, T223CoefficientAt,
      E677TheoremSeries.T223QuotientOp, T223Phi, hτ₅] using
      congrArg T223AffineCoeff.first hrel
  have hslope : bₛ = a₀ * (aₛ * b₀ - b₀ - 1) / (b₀ ^ 2 * bₛ) := by
    simpa [a₀, b₀, aₛ, bₛ, T223CoefficientAt,
      E677TheoremSeries.T223QuotientOp, T223Phi, hτ₅] using
      congrArg T223AffineCoeff.slope hrel
  have hden : b₀ ^ 2 * bₛ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb₀) hbₛ
  have hfirst' : aₛ * (b₀ ^ 2 * bₛ) = 1 - aₛ * b₀ :=
    (eq_div_iff hden).mp hfirst
  have hfirst'' : aₛ * b₀ * (b₀ * bₛ + 1) = 1 := by
    calc
      aₛ * b₀ * (b₀ * bₛ + 1) = aₛ * (b₀ ^ 2 * bₛ) + aₛ * b₀ := by ring
      _ = (1 - aₛ * b₀) + aₛ * b₀ := by rw [hfirst']
      _ = 1 := by ring
  have hslope' : bₛ * (b₀ ^ 2 * bₛ) = a₀ * (aₛ * b₀ - b₀ - 1) :=
    (eq_div_iff hden).mp hslope
  have hslope'' : b₀ ^ 2 * bₛ ^ 2 = a₀ * (aₛ * b₀ - b₀ - 1) := by
    calc
      b₀ ^ 2 * bₛ ^ 2 = bₛ * (b₀ ^ 2 * bₛ) := by ring
      _ = a₀ * (aₛ * b₀ - b₀ - 1) := hslope'
  have hkey : b₀ ^ 2 * bₛ ^ 2 * (b₀ * bₛ + 1) =
      a₀ * (1 - (b₀ + 1) * (b₀ * bₛ + 1)) := by
    calc
      b₀ ^ 2 * bₛ ^ 2 * (b₀ * bₛ + 1) =
          a₀ * (aₛ * b₀ - b₀ - 1) * (b₀ * bₛ + 1) := by rw [hslope'']
      _ = a₀ * (aₛ * b₀ * (b₀ * bₛ + 1) - (b₀ + 1) * (b₀ * bₛ + 1)) := by ring
      _ = a₀ * (1 - (b₀ + 1) * (b₀ * bₛ + 1)) := by rw [hfirst'']
  have hmul : b₀ * (b₀ ^ 2 * bₛ ^ 3 + b₀ * bₛ ^ 2 +
      a₀ * (b₀ + 1) * bₛ + a₀) = 0 := by
    calc
      b₀ * (b₀ ^ 2 * bₛ ^ 3 + b₀ * bₛ ^ 2 +
          a₀ * (b₀ + 1) * bₛ + a₀) =
          b₀ ^ 2 * bₛ ^ 2 * (b₀ * bₛ + 1) -
            a₀ * (1 - (b₀ + 1) * (b₀ * bₛ + 1)) := by ring
      _ = 0 := by rw [hkey]; ring
  have hC : b₀ ^ 2 * bₛ ^ 3 + b₀ * bₛ ^ 2 +
      a₀ * (b₀ + 1) * bₛ + a₀ = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hb₀
  constructor
  · simpa [a₀, b₀, aₛ, bₛ] using hfirst''
  · calc
      b (4 * u + 1) ^ 2 * (b 0) ^ 2 * (b (4 * u + 1)) +
          (b 0) * (b (4 * u + 1)) ^ 2 +
          (a 0) * (b 0 + 1) * b (4 * u + 1) + a 0 =
        b₀ ^ 2 * bₛ ^ 3 + b₀ * bₛ ^ 2 + a₀ * (b₀ + 1) * bₛ + a₀ := by
          simp [a₀, b₀, bₛ]
          ring
      _ = 0 := hC

theorem T223_fixed_row_next_constraint
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    ∀ u : ZMod 7,
      (1 - a 0 * b (4 * u + 1)) *
          (a 0 * b (4 * u + 1) - b (4 * u + 1) - 1 +
            (b (4 * u + 1)) ^ 2 * b 0 * (b 0 * b (4 * u + 1) + 1)) -
        (b (4 * u + 1)) ^ 4 * b 0 * (b 0 * b (4 * u + 1) + 1) = 0 := by
  intro u
  let a₀ := a 0
  let b₀ := b 0
  let aᵤ := a (4 * u + 1)
  let bᵤ := b (4 * u + 1)
  let w := E677TheoremSeries.T223QuotientOp u 5
  let aOut := a (4 * w + 1)
  let bOut := b (4 * w + 1)
  have hb₀ : b₀ ≠ 0 := by simpa [b₀] using hb 0
  have hbᵤ : bᵤ ≠ 0 := by simpa [bᵤ] using hb (4 * u + 1)
  have hτ₅ : (4 * (5 : ZMod 7) + 1) = 0 := by
    have h21 : (21 : ZMod 7) = 0 :=
      (ZMod.natCast_eq_zero_iff 21 7).2 (by norm_num)
    convert h21 using 1 <;> norm_num
  have hcur := T223_fixed_row_slope p a b c hb h u
  have hnext := T223_fixed_row_slope p a b c hb h w
  have hrec := T223_recurrence p a b c hb h 5 u
  have hA : aOut = (1 - a₀ * bᵤ) / (bᵤ ^ 2 * b₀) := by
    simpa [w, a₀, b₀, aᵤ, bᵤ, aOut, bOut, T223CoefficientAt,
      T223Phi, E677TheoremSeries.T223QuotientOp, hτ₅] using
      congrArg T223AffineCoeff.first hrec
  have hB : bOut = aᵤ * (a₀ * bᵤ - bᵤ - 1) / (bᵤ ^ 2 * b₀) := by
    simpa [w, a₀, b₀, aᵤ, bᵤ, aOut, bOut, T223CoefficientAt,
      T223Phi, E677TheoremSeries.T223QuotientOp, hτ₅] using
      congrArg T223AffineCoeff.slope hrec
  have hden : bᵤ ^ 2 * b₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hbᵤ) hb₀
  have hA' : aOut * (bᵤ ^ 2 * b₀) = 1 - a₀ * bᵤ :=
    (eq_div_iff hden).mp hA
  have hB' : bOut * (bᵤ ^ 2 * b₀) = aᵤ * (a₀ * bᵤ - bᵤ - 1) :=
    (eq_div_iff hden).mp hB
  have hcur' : aᵤ * b₀ * (b₀ * bᵤ + 1) = 1 := by
    simpa [a₀, b₀, aᵤ, bᵤ] using hcur.1
  have hnext' : aOut * b₀ * (b₀ * bOut + 1) = 1 := by
    simpa [a₀, b₀, aOut, bOut] using hnext.1
  let D := bᵤ ^ 2 * b₀
  let K := a₀ * bᵤ - bᵤ - 1
  have hD : (1 - a₀ * bᵤ) * b₀ ^ 2 * (bᵤ ^ 2 + aᵤ * K) = D ^ 2 := by
    calc
      (1 - a₀ * bᵤ) * b₀ ^ 2 * (bᵤ ^ 2 + aᵤ * K) =
          (aOut * D) * b₀ * D + (aOut * D) * (bOut * D) * b₀ ^ 2 := by
            rw [hA', hB']
            dsimp [D, K]
            ring
      _ = aOut * b₀ * (b₀ * bOut + 1) * D ^ 2 := by
            dsimp [D]
            ring
      _ = D ^ 2 := by rw [hnext']; ring
  have hD' : ((1 - a₀ * bᵤ) * (bᵤ ^ 2 + aᵤ * K) - bᵤ ^ 4) * b₀ ^ 2 = 0 := by
    calc
      ((1 - a₀ * bᵤ) * (bᵤ ^ 2 + aᵤ * K) - bᵤ ^ 4) * b₀ ^ 2 =
          (1 - a₀ * bᵤ) * b₀ ^ 2 * (bᵤ ^ 2 + aᵤ * K) - D ^ 2 := by
            dsimp [D]
            ring
      _ = 0 := by rw [hD]; ring
  have hinner : (1 - a₀ * bᵤ) * (bᵤ ^ 2 + aᵤ * K) - bᵤ ^ 4 = 0 :=
    (mul_eq_zero.mp hD').resolve_right (pow_ne_zero 2 hb₀)
  have hcurD : aᵤ * (b₀ * (b₀ * bᵤ + 1)) = 1 := by
    calc
      aᵤ * (b₀ * (b₀ * bᵤ + 1)) = aᵤ * b₀ * (b₀ * bᵤ + 1) := by ring
      _ = 1 := hcur'
  have hE : (1 - a₀ * bᵤ) *
      (K + bᵤ ^ 2 * b₀ * (b₀ * bᵤ + 1)) -
      bᵤ ^ 4 * b₀ * (b₀ * bᵤ + 1) = 0 := by
    have hFactor : K + bᵤ ^ 2 * b₀ * (b₀ * bᵤ + 1) =
        (bᵤ ^ 2 + aᵤ * K) * (b₀ * (b₀ * bᵤ + 1)) := by
      calc
        K + bᵤ ^ 2 * b₀ * (b₀ * bᵤ + 1) =
            K * (aᵤ * (b₀ * (b₀ * bᵤ + 1))) +
              bᵤ ^ 2 * b₀ * (b₀ * bᵤ + 1) := by rw [hcurD]; ring
        _ = (bᵤ ^ 2 + aᵤ * K) * (b₀ * (b₀ * bᵤ + 1)) := by ring
    calc
      (1 - a₀ * bᵤ) * (K + bᵤ ^ 2 * b₀ * (b₀ * bᵤ + 1)) -
          bᵤ ^ 4 * b₀ * (b₀ * bᵤ + 1) =
        ((1 - a₀ * bᵤ) * (bᵤ ^ 2 + aᵤ * K) - bᵤ ^ 4) *
          (b₀ * (b₀ * bᵤ + 1)) := by rw [hFactor]; ring
      _ = 0 := by rw [hinner]; ring
  simpa [a₀, b₀, aᵤ, bᵤ, K] using hE

def T223SeedPoly {p : ℕ} (b : ZMod p) : ZMod p :=
  b ^ 8 + 2 * b ^ 6 + b ^ 4 + b ^ 2 + b + 1

def T223SeedA {p : ℕ} (b : ZMod p) : ZMod p :=
  -b ^ 7 + b ^ 6 - 2 * b ^ 5 + b ^ 4 - b ^ 3 - b

def T223SlopeC {p : ℕ} (a b r : ZMod p) : ZMod p :=
  b ^ 2 * r ^ 3 + b * r ^ 2 + a * (b + 1) * r + a

def T223SlopeE {p : ℕ} (a b r : ZMod p) : ZMod p :=
  (1 - a * r) * (a * r - r - 1 + r ^ 2 * b * (b * r + 1)) -
    r ^ 4 * b * (b * r + 1)

def T223CQuot {p : ℕ} (b r : ZMod p) : ZMod p :=
  b ^ 6 - b ^ 5 + 2 * b ^ 4 + b ^ 3 * r - b ^ 3 +
    b ^ 2 * r ^ 2 + b ^ 2 + b * r + 1

def T223EQuot {p : ℕ} (b r : ZMod p) : ZMod p :=
  -b ^ 7 + b ^ 6 * r ^ 3 + b ^ 6 * r - 2 * b ^ 5 * r - 2 * b ^ 5 +
    b ^ 4 * r ^ 3 - b ^ 4 * r ^ 2 + 2 * b ^ 4 * r - b ^ 3 * r ^ 3 -
    2 * b ^ 3 * r - b ^ 3 - b ^ 2 * r ^ 4 + b ^ 2 * r - b * r ^ 3 -
    b + r ^ 3 - r ^ 2 + r - 1

def T223ResultantL {p : ℕ} (b : ZMod p) : ZMod p :=
  -b ^ 10 + b ^ 9 - 2 * b ^ 8 + b ^ 7 + 2 * b ^ 6 - 3 * b ^ 5 +
    4 * b ^ 4 - 3 * b ^ 3 + b ^ 2 + 2

def T223ResultantM {p : ℕ} (b : ZMod p) : ZMod p :=
  b ^ 14 - 2 * b ^ 13 + 6 * b ^ 12 - 7 * b ^ 11 + 10 * b ^ 10 -
    9 * b ^ 9 + 9 * b ^ 8 - 7 * b ^ 7 + 8 * b ^ 6 - 4 * b ^ 5 +
    4 * b ^ 4 - 3 * b ^ 3 + 2 * b ^ 2 + 1

def T223ResultantQ {p : ℕ} (b r : ZMod p) : ZMod p :=
  -b ^ 8 + b ^ 7 * r + b ^ 7 - 3 * b ^ 6 + b ^ 5 * r + b ^ 5 -
    2 * b ^ 4 - b ^ 3 * r ^ 2 + b ^ 3 - b ^ 2 + b * r - 1

def T223ResultantR {p : ℕ} (b : ZMod p) : ZMod p :=
  -6 * b ^ 7 + 15 * b ^ 6 - 17 * b ^ 5 + 21 * b ^ 4 - 3 * b ^ 3 -
    6 * b ^ 2 - b + 12

def T223ResultantS {p : ℕ} (b : ZMod p) : ZMod p :=
  b ^ 2 * (T223ResultantM b) ^ 2 -
    (b ^ 3 + b) * (T223ResultantL b * b ^ 3) * T223ResultantM b +
    (b ^ 6 - b ^ 5 + 2 * b ^ 4 - b ^ 3 + b ^ 2 + 1) *
      (T223ResultantL b * b ^ 3) ^ 2

def T223ResultantU {p : ℕ} (b : ZMod p) : ZMod p :=
  9804 * b ^ 6 - 44880 * b ^ 5 + 30319 * b ^ 4 - 37183 * b ^ 3 +
    58008 * b ^ 2 + 78495 * b + 127895

def T223ResultantV {p : ℕ} (b : ZMod p) : ZMod p :=
  1634 * b ^ 7 - 3395 * b ^ 6 - 4796 * b ^ 5 - 17809 * b ^ 4 -
    22225 * b ^ 3 - 28618 * b ^ 2 - 18046 * b - 10162

def T223ResultantW {p : ℕ} (b : ZMod p) : ZMod p :=
  b ^ 24 - 3 * b ^ 23 + 9 * b ^ 22 - 17 * b ^ 21 + 29 * b ^ 20 -
    37 * b ^ 19 + 44 * b ^ 18 - 46 * b ^ 17 + 54 * b ^ 16 -
    74 * b ^ 15 + 98 * b ^ 14 - 110 * b ^ 13 + 105 * b ^ 12 -
    82 * b ^ 11 + 65 * b ^ 10 - 62 * b ^ 9 + 53 * b ^ 8 -
    24 * b ^ 7 - 2 * b ^ 6 + 11 * b ^ 5 + 3 * b ^ 4 - 16 * b ^ 3 +
    6 * b ^ 2 + 13 * b - 12

theorem T223_seed_C_factor {p : ℕ} (b r : ZMod p) :
    T223SlopeC (T223SeedA b) b r =
      (r - b) * T223CQuot b r - T223SeedPoly b * r := by
  dsimp [T223SlopeC, T223SeedA, T223CQuot, T223SeedPoly]
  ring

theorem T223_seed_E_factor {p : ℕ} (b r : ZMod p) :
    T223SlopeE (T223SeedA b) b r =
      (r - b) * T223EQuot b r + T223SeedPoly b *
        (-b ^ 6 * r ^ 2 + 2 * b ^ 5 * r ^ 2 - 3 * b ^ 4 * r ^ 2 +
          2 * b ^ 3 * r ^ 2 - b ^ 2 * r ^ 2 + b * r ^ 4 - r ^ 4 +
          r ^ 3 - r ^ 2 - 1) := by
  dsimp [T223SlopeE, T223SeedA, T223EQuot, T223SeedPoly]
  ring

theorem T223_resultant_remainder {p : ℕ} (b r : ZMod p) :
    b ^ 3 * T223EQuot b r = T223ResultantQ b r * T223CQuot b r +
      T223ResultantL b * b ^ 3 * r + T223ResultantM b := by
  dsimp [T223EQuot, T223ResultantQ, T223ResultantL,
    T223ResultantM, T223CQuot]
  ring

theorem T223_resultant_identity {p : ℕ} (b : ZMod p) :
    T223ResultantS b = T223ResultantR b +
      T223SeedPoly b * T223ResultantW b := by
  dsimp [T223ResultantS, T223ResultantR, T223ResultantW,
    T223ResultantL, T223ResultantM, T223SeedPoly]
  ring

theorem T223_bezout_identity {p : ℕ} (b : ZMod p) :
    T223ResultantU b * T223SeedPoly b + T223ResultantV b * T223ResultantR b =
      (5951 : ZMod p) := by
  dsimp [T223ResultantU, T223SeedPoly, T223ResultantV, T223ResultantR]
  ring

theorem T223_slope_exceptional_prime
    (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c))
    (u : ZMod 7)
    (hne : b (4 * u + 1) ≠ b 0) : (p = 11 ∨ p = 541) ∧
      T223SeedPoly (b 0) = 0 ∧ T223ResultantR (b 0) = 0 ∧
      T223CQuot (b 0) (b (4 * u + 1)) = 0 ∧
      T223EQuot (b 0) (b (4 * u + 1)) = 0 := by
  let b₀ := b 0
  let r := b (4 * u + 1)
  have hseed := T223_seed_polynomial p a b c hb h
  have hP : T223SeedPoly b₀ = 0 := by
    simpa [T223SeedPoly, b₀] using hseed.1
  have ha : a 0 = T223SeedA b₀ := by
    simpa [T223SeedA, b₀] using hseed.2
  have hCraw := (T223_fixed_row_slope p a b c hb h u).2
  have hEraw := T223_fixed_row_next_constraint p a b c hb h u
  have hC : T223SlopeC (T223SeedA b₀) b₀ r = 0 := by
    convert hCraw using 1 <;> (simp [T223SlopeC, T223SeedA, b₀, r, ha]; ring)
  have hE : T223SlopeE (T223SeedA b₀) b₀ r = 0 := by
    simpa [T223SlopeE, T223SeedA, b₀, r, ha] using hEraw
  have hCfact : T223SlopeC (T223SeedA b₀) b₀ r =
      (r - b₀) * T223CQuot b₀ r := by
    simpa [hP] using T223_seed_C_factor b₀ r
  have hEfact : T223SlopeE (T223SeedA b₀) b₀ r =
      (r - b₀) * T223EQuot b₀ r := by
    simpa [hP] using T223_seed_E_factor b₀ r
  have hrne : r - b₀ ≠ 0 := sub_ne_zero.mpr (by simpa [r, b₀] using hne)
  have hCq : T223CQuot b₀ r = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hrne
    calc
      (r - b₀) * T223CQuot b₀ r = T223SlopeC (T223SeedA b₀) b₀ r := hCfact.symm
      _ = 0 := hC
  have hEq : T223EQuot b₀ r = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hrne
    calc
      (r - b₀) * T223EQuot b₀ r = T223SlopeE (T223SeedA b₀) b₀ r := hEfact.symm
      _ = 0 := hE
  have hlin : T223ResultantL b₀ * b₀ ^ 3 * r + T223ResultantM b₀ = 0 := by
    have hrem := T223_resultant_remainder b₀ r
    rw [hEq, hCq] at hrem
    simpa using hrem.symm
  have hLr : T223ResultantL b₀ * b₀ ^ 3 * r = -T223ResultantM b₀ := by
    linear_combination hlin
  have hCq' : b₀ ^ 2 * r ^ 2 + (b₀ ^ 3 + b₀) * r +
      (b₀ ^ 6 - b₀ ^ 5 + 2 * b₀ ^ 4 - b₀ ^ 3 + b₀ ^ 2 + 1) = 0 := by
    convert hCq using 1 <;> dsimp [T223CQuot] <;> ring
  have hCqmul : (b₀ ^ 2 * r ^ 2 + (b₀ ^ 3 + b₀) * r +
      (b₀ ^ 6 - b₀ ^ 5 + 2 * b₀ ^ 4 - b₀ ^ 3 + b₀ ^ 2 + 1)) *
      (T223ResultantL b₀ * b₀ ^ 3) ^ 2 = 0 := by
    rw [hCq']
    ring
  have hSexp : b₀ ^ 2 * (T223ResultantL b₀ * b₀ ^ 3 * r) ^ 2 +
      (b₀ ^ 3 + b₀) * (T223ResultantL b₀ * b₀ ^ 3 * r) *
        (T223ResultantL b₀ * b₀ ^ 3) +
      (b₀ ^ 6 - b₀ ^ 5 + 2 * b₀ ^ 4 - b₀ ^ 3 + b₀ ^ 2 + 1) *
        (T223ResultantL b₀ * b₀ ^ 3) ^ 2 = 0 := by
    linear_combination hCqmul
  have hS : T223ResultantS b₀ = 0 := by
    calc
      T223ResultantS b₀ =
          b₀ ^ 2 * (T223ResultantL b₀ * b₀ ^ 3 * r) ^ 2 +
            (b₀ ^ 3 + b₀) * (T223ResultantL b₀ * b₀ ^ 3 * r) *
              (T223ResultantL b₀ * b₀ ^ 3) +
            (b₀ ^ 6 - b₀ ^ 5 + 2 * b₀ ^ 4 - b₀ ^ 3 + b₀ ^ 2 + 1) *
              (T223ResultantL b₀ * b₀ ^ 3) ^ 2 := by
                rw [hLr]
                dsimp [T223ResultantS, T223ResultantL, T223ResultantM]
                ring
      _ = 0 := hSexp
  have hR : T223ResultantR b₀ = 0 := by
    have hident := T223_resultant_identity b₀
    rw [hP, hS] at hident
    simpa using hident.symm
  have hbez := T223_bezout_identity b₀
  rw [hP, hR] at hbez
  have h5951 : (5951 : ZMod p) = 0 := by simpa using hbez.symm
  have hdiv : p ∣ 5951 := (ZMod.natCast_eq_zero_iff 5951 p).mp h5951
  have hfactor : 5951 = 11 * 541 := by norm_num
  rw [hfactor] at hdiv
  refine ⟨?_, hP, hR, hCq, hEq⟩
  rcases (Fact.out : Nat.Prime p).dvd_mul.mp hdiv with hp11 | hp541
  · have h11 : Nat.Prime 11 := by norm_num
    rcases h11.eq_one_or_self_of_dvd p hp11 with hp1 | hpeq
    · exact False.elim ((Fact.out : Nat.Prime p).ne_one hp1)
    · exact Or.inl hpeq
  · have h541 : Nat.Prime 541 := by norm_num
    rcases h541.eq_one_or_self_of_dvd p hp541 with hp1 | hpeq
    · exact False.elim ((Fact.out : Nat.Prime p).ne_one hp1)
    · exact Or.inr hpeq



-- The checks enumerate two small, specified sets of field residues in the kernel.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem t223_residues_11 :
    ∀ b r : ZMod 11, T223SeedPoly b = 0 → T223ResultantR b = 0 →
      T223CQuot b r = 0 → T223EQuot b r = 0 → r = b := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem t223_seed_541 :
    ∀ b : ZMod 541, T223SeedPoly b = 0 → T223ResultantR b = 0 → b = 134 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem t223_slope_541 :
    ∀ r : ZMod 541, T223CQuot 134 r = 0 → T223EQuot 134 r = 0 → r = 40 := by
  decide +kernel

private theorem t223_tau_surjective :
    Function.Surjective (fun u : ZMod 7 => 4 * u + 1) := by
  intro s
  refine ⟨2 * (s - 1), ?_⟩
  change 4 * (2 * (s - 1)) + 1 = s
  have h7 : (7 : ZMod 7) = 0 := by decide
  linear_combination (s - 1) * h7

private theorem t223_reindexed
    (p : ℕ) [Fact p.Prime] (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c))
    (s t : ZMod 7) :
    (⟨a (s + 4 * t), b (s + 4 * t), c (s + 4 * t)⟩ : T223AffineCoeff (ZMod p)) =
      T223Phi ⟨a t, b t, c t⟩ ⟨a s, b s, c s⟩ := by
  obtain ⟨u, hu⟩ := t223_tau_surjective s
  change 4 * u + 1 = s at hu
  obtain ⟨v, hv⟩ := t223_tau_surjective t
  change 4 * v + 1 = t at hv
  have hi : 4 * E677TheoremSeries.T223QuotientOp v u + 1 = s + 4 * t := by
    rw [← hu, ← hv]
    unfold E677TheoremSeries.T223QuotientOp
    ring
  simpa only [T223CoefficientAt, hu, hv, hi] using T223_recurrence p a b c hb h u v

private theorem t223_next_value_541 :
    (212 * (129 * 40 - 40 - 1) : ZMod 541) = 244 * (40 ^ 2 * 134) := by
  decide +kernel

private theorem t223_uniform_slopes
    (p : ℕ) [Fact p.Prime] (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c)) :
    ∀ s, b s = b 0 := by
  intro s
  obtain ⟨u, hu⟩ := t223_tau_surjective s
  change 4 * u + 1 = s at hu
  by_contra hn
  obtain ⟨hp, hP, hR, hC, hE⟩ :=
    T223_slope_exceptional_prime p a b c hb h u (by simpa only [hu] using hn)
  rw [hu] at hC hE
  rcases hp with hp | hp
  · subst p
    exact hn (t223_residues_11 (b 0) (b s) hP hR hC hE)
  · subst p
    have hb0 := t223_seed_541 (b 0) hP hR
    rw [hb0] at hC hE
    have hbs := t223_slope_541 (b s) hC hE
    have ha0 : a 0 = 129 := by
      calc
        a 0 = T223SeedA (b 0) := (T223_seed_polynomial 541 a b c hb h).2
        _ = 129 := by rw [hb0]; rfl
    have h1 := (T223_fixed_row_slope 541 a b c hb h u).1
    rw [hu, hb0, hbs] at h1
    have has : a s = 212 := by
      calc
        a s = (a s * 134 * (134 * 40 + 1)) * 212 := by
          calc
            a s = a s * (134 * (134 * 40 + 1) * 212) := by
              rw [show (134 * (134 * 40 + 1) * 212 : ZMod 541) = 1 by rfl, mul_one]
            _ = _ := by ring
        _ = 212 := by rw [h1, one_mul]
    have hnext := congrArg T223AffineCoeff.slope (t223_reindexed 541 a b c hb h 0 s)
    change b (0 + 4 * s) = a s * (a 0 * b s - b s - 1) / (b s ^ 2 * b 0) at hnext
    rw [zero_add, has, ha0, hbs, hb0] at hnext
    have h244 : b (4 * s) = 244 := hnext.trans ((div_eq_iff (of_decide_eq_true rfl)).2 t223_next_value_541)
    obtain ⟨v, hv⟩ := t223_tau_surjective (4 * s)
    change 4 * v + 1 = 4 * s at hv
    have hnextC := (T223_fixed_row_slope 541 a b c hb h v).2
    rw [hv, h244, hb0, ha0] at hnextC
    exact (of_decide_eq_true rfl : (244 ^ 2 * 134 ^ 2 * 244 + 134 * 244 ^ 2 +
      129 * (134 + 1) * 244 + 129 : ZMod 541) ≠ 0) hnextC

private theorem t223_neg_seed_5 : T223SeedA (-1 : ZMod 5) = 2 := by
  decide +kernel

private theorem t223_neg_constant_factor_5 :
    (2 * (-1) ^ 2 + (-1) ^ 2 + (-1) + 1 : ZMod 5) = 3 := by
  decide +kernel

private theorem t223_uniform_constants
    (p : ℕ) [Fact p.Prime] (a b c : ZMod 7 → ZMod p)
    (hb : ∀ s, b s ≠ 0)
    (h : FiniteMagmaE677.E677 (E677TheoremSeries.T223Operation p a b c))
    (ha : ∀ s, a s = a 0) (hs : ∀ s, b s = b 0) :
    ∀ s, c s = c 0 := by
  have hconst (s t : ZMod 7) :
      c (s + 4 * t) * (b 0 ^ 2 * b 0) =
        a 0 * c t * b 0 - (1 + b 0) * c t - b 0 ^ 2 * c s := by
    have hr := congrArg T223AffineCoeff.constant (t223_reindexed p a b c hb h s t)
    change c (s + 4 * t) =
      (a s * c t * b t - (1 + b t) * c t - b t ^ 2 * c s) /
        (b t ^ 2 * b s) at hr
    rw [ha s, hs s, hs t] at hr
    exact (eq_div_iff (mul_ne_zero (pow_ne_zero 2 (hb 0)) (hb 0))).mp hr
  by_cases hneg : b 0 = -1
  · have hP : T223SeedPoly (b 0) = 0 := (T223_seed_polynomial p a b c hb h).1
    have h5 : (5 : ZMod p) = 0 := by
      calc
        (5 : ZMod p) = T223SeedPoly (-1) := by unfold T223SeedPoly; ring
        _ = 0 := by simpa only [hneg] using hP
    have hp : p = 5 := by
      rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p
        ((ZMod.natCast_eq_zero_iff 5 p).1 h5) with hp | hp
      · exact ((Fact.out : Nat.Prime p).ne_one hp).elim
      · exact hp
    subst p
    have ha0 : a 0 = 2 := by
      calc
        a 0 = T223SeedA (b 0) := (T223_seed_polynomial 5 a b c hb h).2
        _ = 2 := by rw [hneg]; exact t223_neg_seed_5
    have hc0 := (T223_seed_equations 5 a b c h).2.2
    rw [hneg, ha0, t223_neg_constant_factor_5] at hc0
    have hz : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right (of_decide_eq_true rfl)
    have hshift (t : ZMod 7) : c (4 * t) = 2 * c t := by
      have hh := hconst 0 t
      rw [zero_add, hneg, ha0, hz] at hh
      linear_combination -hh
    intro s
    have hi : 4 * (4 * (4 * s)) = s := by
      have h63 : (63 : ZMod 7) = 0 := by decide
      linear_combination s * h63
    have hcycle : c s = 2 * (2 * (2 * c s)) := by
      calc
        c s = c (4 * (4 * (4 * s))) := congrArg c hi.symm
        _ = _ := by rw [hshift (4 * (4 * s)), hshift (4 * s), hshift s]
    have hd : c s = (7 : ZMod 5) * c s + c s := by
      calc
        c s = 2 * (2 * (2 * c s)) := hcycle
        _ = _ := by ring
    rw [show (7 : ZMod 5) = 2 by rfl] at hd
    have he : (2 : ZMod 5) * c s = 0 := by linear_combination -hd
    exact ((mul_eq_zero.mp he).resolve_left (of_decide_eq_true rfl)).trans hz.symm
  · intro s
    have h1 := hconst s 0
    have h0 := hconst 0 0
    simp only [mul_zero, add_zero] at h1 h0
    have hprod : b 0 ^ 2 * (b 0 + 1) * (c s - c 0) = 0 := by
      linear_combination h1 - h0
    have hc := (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (pow_ne_zero 2 (hb 0)) (by
        intro hh
        exact hneg (by linear_combination hh)))
    exact sub_eq_zero.mp hc

theorem solution
    (p : ℕ) [Fact p.Prime] (a b c : ZMod 7 → ZMod p) :
    E677TheoremSeries.T223Conclusion p a b c := by
  intro hb h
  have hs := t223_uniform_slopes p a b c hb h
  have hseed := (T223_seed_equations p a b c h).1
  have hseed' : a 0 * (b 0 * (b 0 * b 0 + 1)) = 1 := by
    linear_combination hseed
  have hfac : b 0 * (b 0 * b 0 + 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hseed'
    exact zero_ne_one hseed'
  have ha (s : ZMod 7) : a s = a 0 := by
    obtain ⟨u, hu⟩ := t223_tau_surjective s
    change 4 * u + 1 = s at hu
    have hh := (T223_fixed_row_slope p a b c hb h u).1
    rw [hu, hs s, mul_assoc] at hh
    exact mul_right_cancel₀ hfac (hh.trans hseed'.symm)
  have hc := t223_uniform_constants p a b c hb h ha hs
  refine ⟨?_, ?_⟩
  · intro s t
    rw [ha s, ha t, hs s, hs t, hc s, hc t]
  · let op := E677TheoremSeries.T223Operation p a b c
    have leftInj (y : ZMod p × ZMod 7) : Function.Injective (op y) := by
      classical
      have hs' : Set.SurjOn (op y) (↑(Finset.univ : Finset (ZMod p × ZMod 7)))
          (↑(Finset.univ : Finset (ZMod p × ZMod 7))) := by
        intro x _
        exact ⟨op x (op (op y x) y), Finset.mem_univ _, (h x y).symm⟩
      have hi := Finset.injOn_of_surjOn_of_card_le (op y)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) hs' (by rfl)
      intro a b hab
      exact hi (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hna : a 0 ≠ 0 := by
      intro hz
      simp [hz] at hseed
    intro x
    let y : ZMod p × ZMod 7 :=
      ((x.1 - b 0 * x.1 - c 0) / a 0, 5)
    have hfix : op y x = x := by
      apply Prod.ext
      · change a (4 * 5 + 1) * ((x.1 - b 0 * x.1 - c 0) / a 0) +
          b (4 * 5 + 1) * x.1 + c (4 * 5 + 1) = x.1
        rw [ha (4 * 5 + 1), hs (4 * 5 + 1), hc (4 * 5 + 1)]
        field_simp
        ring
      · change x.2 + 4 * 5 + 1 = x.2
        have h21 : (21 : ZMod 7) = 0 := by decide
        linear_combination h21
    have hy : op x (op x y) = x := leftInj y (by
      have hh : op y (op x (op (op y x) y)) = x := (h x y).symm
      rw [hfix] at hh
      exact hh.trans hfix.symm)
    have hz : op x (op x (op (op x x) x)) = x := (h x x).symm
    have heq := leftInj x (leftInj x (hy.trans hz.symm))
    exact (heq ▸ hfix).symm

#print axioms solution
