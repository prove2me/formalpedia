-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_10_6
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T17:04:19.166372+00:00
-- url     : https://prove2.me/submissions/f249d141-9cc5-405a-a1d2-fd7fdfd59031

import Definitions.hex_70.hex_7b.Def_PriceCapacities_LowerBound_Pattern
namespace ProjectionLowerBoundProof
section

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

structure WeightedPointSet (X : Type u) where
  weight : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ weight x

namespace WeightedPointSet

variable {X : Type u}

def support (P : WeightedPointSet X) : Finset X := P.weight.support

def sum (P : WeightedPointSet X) (f : X → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * f x

def mass (P : WeightedPointSet X) : ℝ := P.sum (fun _ => 1)

@[simp] theorem mass_eq_sum (P : WeightedPointSet X) :
    P.mass = ∑ x ∈ P.support, P.weight x := by
  simp [mass, sum]

theorem sum_nonneg (P : WeightedPointSet X) {f : X → ℝ}
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : 0 ≤ P.sum f := by
  exact Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hf x hx)

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

end WeightedPointSet

/-- Coordinates on R^d. Costs use the explicit L2 formula in `squaredDistance`,
never the default function-space (supremum) metric. -/
abbrev Euclidean (d : ℕ) := Fin d → ℝ

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

/-- A fixed linear, norm-preserving inclusion of a pattern coordinate block.
Keeping this explicit prevents a measurement theorem from accidentally
quantifying over all ambient directions. -/
structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem normSq_nonneg (x : I → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

def absProjection (θ y : I → ℝ) : ℝ := |dot θ y|

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

def average {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

theorem average_nonneg {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ average f := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem average_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : average f ≤ average g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

@[simp] theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, h]

theorem average_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    average (fun a => f a + g a) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_sum (f : I → T → ℝ) :
    average (fun t => ∑ i, f i t) = ∑ i, average (f i) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

abbrev PatternIndex (r : ℕ) := Fin r → Bool

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

def cubeRep (r : ℕ) (s : PatternIndex r) : Euclidean (r + 1) :=
  Fin.cases (1 / Real.sqrt (r + 1 : ℕ))
    (fun i => cubeSign (s i) / Real.sqrt (r + 1 : ℕ))

theorem pattern_card (r : ℕ) : Fintype.card (PatternIndex r) = 2 ^ r := by
  simp [PatternIndex]

theorem cubeRep_normSq (r : ℕ) (s : PatternIndex r) : normSq (cubeRep r s) = 1 := by
  have hN : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hNne : ((r + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN
  have hsqrt : (Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ 2 = (r + 1 : ℕ) :=
    Real.sq_sqrt (le_of_lt hN)
  have hentry (i : Fin (r + 1)) : (cubeRep r s i) ^ 2 = 1 / (r + 1 : ℕ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [cubeRep, Fin.cases_zero, div_pow, one_pow, hsqrt]
    · simp only [cubeRep, Fin.cases_succ, div_pow, cubeSign_sq, hsqrt]
  unfold normSq dot
  simp_rw [← pow_two, hentry]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    using mul_inv_cancel₀ hNne

def projectionTarget (r : ℕ) (w : PatternIndex r → ℚ) (θ : PatternIndex r) : ℝ :=
  average (fun x => (w x : ℝ) * absProjection (cubeRep r θ) (cubeRep r x))

def sparseProjection (r m : ℕ) (y : Fin m → Euclidean (r + 1))
    (θ : PatternIndex r) : ℝ := ∑ j, absProjection (cubeRep r θ) (y j)

/-- Exactly the average-error property in Lemma 10.6, with rational weights
as chosen in its proof. Nonnegative coefficients are absorbed in y. -/
def ProjectionHardness (r : ℕ) (c : ℝ) (w : PatternIndex r → ℚ) : Prop :=
  ∀ m : ℕ, ∀ y : Fin m → Euclidean (r + 1),
    (m : ℝ) ≤ c * Fintype.card (PatternIndex r) / ((r + 1 : ℕ) : ℝ) ^ 2 →
    c / Real.sqrt ((Fintype.card (PatternIndex r) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3) ≤
      average (fun θ => |projectionTarget r w θ - sparseProjection r m y θ|)

def Lemma10_6Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ r : ℕ,
    Even (r + 1) → d₀ ≤ r + 1 →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧ ProjectionHardness r c w

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def walshBit (s x : Bool) : ℝ := if s && x then -1 else 1

def walshCharacter {r : ℕ} (s x : PatternIndex r) : ℝ := ∏ i, walshBit (s i) (x i)

theorem walshBit_orthogonality (s t : Bool) :
    (∑ b : Bool, walshBit s b * walshBit t b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [walshBit, Fintype.sum_bool]

theorem walsh_orthogonality {r : ℕ} (s t : PatternIndex r) :
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
      if s = t then (2 : ℝ) ^ r else 0 := by
  calc
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
        ∑ x : PatternIndex r, ∏ i, (walshBit (s i) (x i) * walshBit (t i) (x i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin r, ∑ b : Bool, walshBit (s i) b * walshBit (t i) b :=
      (Fintype.prod_sum (fun i b => walshBit (s i) b * walshBit (t i) b)).symm
    _ = ∏ i : Fin r, if s i = t i then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact walshBit_orthogonality _ _
    _ = if s = t then (2 : ℝ) ^ r else 0 := by
      by_cases hst : s = t
      · subst t
        simp
      · have hcoord : ∃ i, s i ≠ t i := by
          by_contra hn
          apply hst
          funext i
          by_contra hi
          exact hn ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hcoord
        rw [if_neg hst]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def cubeXor {r : ℕ} (x y : PatternIndex r) : PatternIndex r := fun i => Bool.xor (x i) (y i)

theorem cubeXor_involutive {r : ℕ} (x : PatternIndex r) : Function.Involutive (cubeXor x) := by
  intro y
  funext i
  dsimp only [cubeXor]
  cases x i <;> cases y i <;> rfl

def cubeXorEquiv {r : ℕ} (x : PatternIndex r) : PatternIndex r ≃ PatternIndex r :=
  { toFun := cubeXor x
    invFun := cubeXor x
    left_inv := cubeXor_involutive x
    right_inv := cubeXor_involutive x }

theorem walshCharacter_xor {r : ℕ} (s x y : PatternIndex r) :
    walshCharacter s (cubeXor x y) = walshCharacter s x * walshCharacter s y := by
  rw [walshCharacter, walshCharacter, walshCharacter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  dsimp only [cubeXor]
  cases s i <;> cases x i <;> cases y i <;> norm_num [walshBit]

/-- Every translation-invariant cube kernel has the Walsh characters as
eigenvectors. The eigenvalue is its finite Fourier coefficient. -/
theorem walsh_convolution_diagonalization {r : ℕ} (f : PatternIndex r → ℝ)
    (s θ : PatternIndex r) :
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
      walshCharacter s θ * (∑ u : PatternIndex r, f u * walshCharacter s u) := by
  calc
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
        ∑ u : PatternIndex r, f (cubeXor θ (cubeXor θ u)) * walshCharacter s (cubeXor θ u) :=
      ((cubeXorEquiv θ).sum_comp (fun x => f (cubeXor θ x) * walshCharacter s x)).symm
    _ = ∑ u : PatternIndex r, f u * (walshCharacter s θ * walshCharacter s u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(cubeXor_involutive θ) u, walshCharacter_xor]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring

theorem cubeSign_mul_xor (a b : Bool) :
    cubeSign a * cubeSign b = walshBit true (Bool.xor a b) := by
  cases a <;> cases b <;> norm_num [cubeSign, walshBit]

theorem cubeRep_dot_xor (r : ℕ) (θ x : PatternIndex r) :
    dot (cubeRep r θ) (cubeRep r x) =
      (1 + ∑ i : Fin r, walshBit true (cubeXor θ x i)) / ((r + 1 : ℕ) : ℝ) := by
  have hd : 0 ≤ ((r + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) := by nlinarith [Real.sq_sqrt hd]
  unfold dot cubeRep
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp_rw [div_mul_div_comm, hs, one_mul, cubeSign_mul_xor]
  rw [← Finset.sum_div]
  dsimp only [cubeXor]
  ring

def projectionCubeKernel (r : ℕ) (g : PatternIndex r) : ℝ :=
  |(1 + ∑ i : Fin r, walshBit true (g i)) / ((r + 1 : ℕ) : ℝ)|

/-- Diagonalization of the actual normalized absolute-projection matrix.
Its quantitative eigenvalue estimates remain separate obligations. -/
theorem projection_matrix_walsh_eigenidentity (r : ℕ) (s θ : PatternIndex r) :
    (∑ x : PatternIndex r,
      (absProjection (cubeRep r θ) (cubeRep r x) / (2 : ℝ) ^ r) * walshCharacter s x) =
      walshCharacter s θ *
        ((∑ u : PatternIndex r, projectionCubeKernel r u * walshCharacter s u) / (2 : ℝ) ^ r) := by
  have hkernel (x : PatternIndex r) :
      absProjection (cubeRep r θ) (cubeRep r x) = projectionCubeKernel r (cubeXor θ x) := by
    rw [absProjection, cubeRep_dot_xor]
    rfl
  simp_rw [hkernel]
  calc
    (∑ x : PatternIndex r, (projectionCubeKernel r (cubeXor θ x) / (2 : ℝ) ^ r) * walshCharacter s x) =
        (∑ x : PatternIndex r, projectionCubeKernel r (cubeXor θ x) * walshCharacter s x) / (2 : ℝ) ^ r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by rw [walsh_convolution_diagonalization]; ring

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def normalizedCentralBinom (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem normalizedCentralBinom_pos (n : ℕ) : 0 < normalizedCentralBinom n := by
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem normalizedCentralBinom_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * normalizedCentralBinom (n + 1) =
      ((n : ℝ) + 1 / 2) * normalizedCentralBinom n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinom
  rw [pow_succ]
  field_simp
  nlinarith

theorem central_binomial_lower_squared (n : ℕ) :
    1 ≤ (4 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : ((n : ℝ) + 1) ^ 2 * (4 * n + 1) ≤
        (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤
            ((n : ℝ) + 1) ^ 2 * ((4 * n + 1) * normalizedCentralBinom n ^ 2) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
        _ ≤ (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 * normalizedCentralBinom n ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ = (4 * n + 5) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by ring
        _ = (4 * n + 5) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by rw [h]
        _ = _ := by ring
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 * 1 ≤
      ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

theorem central_binomial_upper_squared (n : ℕ) :
    (3 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : (3 * (n : ℝ) + 4) * ((n : ℝ) + 1 / 2) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * (3 * n + 1) := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 *
        ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 := by
      calc
        ((n : ℝ) + 1) ^ 2 * ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) =
            (3 * n + 4) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by ring
        _ = (3 * n + 4) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by rw [h]
        _ ≤ ((n : ℝ) + 1) ^ 2 * ((3 * n + 1) * normalizedCentralBinom n ^ 2) := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ ≤ ((n : ℝ) + 1) ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 *
      ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 * 1 by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

/-- The upper estimate for the binomial coefficient in the denominator of (36).
Enlarge the top index to the next even integer to use the central bound. -/
theorem choose_mul_sqrt_le (n j : ℕ) :
    (n.choose j : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ 2 * 2 ^ n := by
  let m := (n + 1) / 2
  have h₁ : n ≤ 2 * m := by dsimp [m]; omega
  have h₂ : 2 * m ≤ n + 1 := by dsimp [m]; omega
  have hchoose : (n.choose j : ℝ) ≤ m.centralBinom := by
    exact_mod_cast (Nat.choose_le_choose j h₁).trans (Nat.choose_le_centralBinom j m)
  have htop : (n : ℝ) + 1 ≤ 3 * m + 1 := by
    exact_mod_cast (by omega : n + 1 ≤ 3 * m + 1)
  have hsquare := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hsq : (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, hsquare]
    exact (mul_le_mul_of_nonneg_left htop (sq_nonneg _)).trans
      (by simpa only [mul_comm] using central_binomial_upper_squared m)
  have hnorm : normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
    nlinarith only [hsq, sq_nonneg (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) - 1)]
  have hpow : (4 : ℝ) ^ m ≤ 2 * 2 ^ n := by
    calc
      (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) h₂
      _ = _ := by ring
  calc
    (n.choose j : ℝ) * _ ≤ (m.centralBinom : ℝ) * _ :=
      mul_le_mul_of_nonneg_right hchoose (Real.sqrt_nonneg _)
    _ = (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) * 4 ^ m := by
      unfold normalizedCentralBinom
      field_simp
    _ ≤ 4 ^ m := by simpa using mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (4 : ℝ) ^ m)
    _ ≤ _ := hpow

/-- Uniform lower bound on the absolute value of the closed expression (36).
Here `n = d/2 - 1` and the Walsh level is `2*j + 2`. -/
theorem projection_coefficient_lower (n j : ℕ) (hj : j ≤ n) :
    1 / (4 * Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3)) ≤
      normalizedCentralBinom j * normalizedCentralBinom (n - j) /
        ((2 * (n : ℝ) + 2) * n.choose j) := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs₂ : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hroot : Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3) =
      2 * 2 ^ n * (2 * (n : ℝ) + 2) * s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [pow_succ, mul_comm 2 n, pow_mul, mul_pow, hs₂]
    ring
  have hcent (i : ℕ) (hi : i ≤ n) : 1 ≤ 2 * s * normalizedCentralBinom i := by
    have hr : (4 * (i : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) := by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      linarith
    have h := (central_binomial_lower_squared i).trans
      (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    have hsq : 1 ≤ (2 * s * normalizedCentralBinom i) ^ 2 := by
      rw [mul_pow, mul_pow, hs₂]
      nlinarith only [h]
    have hpos : 0 < 2 * s * normalizedCentralBinom i :=
      mul_pos (by positivity) (normalizedCentralBinom_pos i)
    exact (one_le_pow_iff_of_nonneg hpos.le (by decide : (2 : ℕ) ≠ 0)).1 hsq
  have hprod := mul_le_mul (hcent j hj) (hcent (n - j) (Nat.sub_le _ _)) (by norm_num)
    (le_of_lt (mul_pos (by positivity) (normalizedCentralBinom_pos _)))
  have hchoose := choose_mul_sqrt_le n j
  change (n.choose j : ℝ) * s ≤ 2 * 2 ^ n at hchoose
  have hden : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [hroot, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcombined := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (n.choose j : ℝ))
  have hbounded := mul_le_mul_of_nonneg_right hchoose
    (show 0 ≤ 4 * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) from
      le_of_lt (mul_pos (mul_pos (by positivity) (normalizedCentralBinom_pos _))
        (normalizedCentralBinom_pos _)))
  have hfinal : (n.choose j : ℝ) ≤
      8 * 2 ^ n * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) := by
    nlinarith only [hcombined, hbounded]
  have := mul_le_mul_of_nonneg_right hfinal (by positivity : 0 ≤ 2 * (n : ℝ) + 2)
  linarith only [this]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
open Finset Polynomial
namespace CapacitatedCoresets

/-- Sum of the signs of intersections with a fixed subset, on one level
of the Boolean cube. -/
theorem signed_level_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Finset ι) (hUV : U ⊆ V) (l : ℕ) :
    (∑ S ∈ V.powersetCard l, (-1 : ℝ) ^ (S ∩ U).card) =
      (((1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) : ℝ[X])).coeff l := by
  classical
  let a (i : ι) : ℝ := if i ∈ U then -1 else 1
  have hprod (S : Finset ι) : (∏ i ∈ S, a i) = (-1 : ℝ) ^ (S ∩ U).card := by
    simp [a, Finset.prod_ite, Finset.filter_mem_eq_inter]
  have hterm (i : ι) : 1 + C (a i) * X =
      if i ∈ U then 1 - X else 1 + X := by
    by_cases h : i ∈ U <;> simp [a, h, sub_eq_add_neg]
  have hpoly : (∏ i ∈ V, (1 + C (a i) * X)) =
      (1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) := by
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter,
      Finset.inter_eq_right.mpr hUV]
    simp [Finset.card_sdiff_of_subset hUV]
  have hexpand : (∏ i ∈ V, (1 + C (a i) * X)) =
      ∑ S ∈ V.powerset, C ((-1 : ℝ) ^ (S ∩ U).card) * X ^ S.card := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, ← map_prod, hprod]
    simp
  rw [← hpoly, hexpand, Polynomial.finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp [eq_comm]

/-- Double count the signed pairs of subsets, first fixing the first set,
then fixing the second. This is the coefficient identity before (36). -/
theorem signed_level_reciprocity (n a b : ℕ) :
    (n.choose a : ℝ) * (((1-X)^a * (1+X)^(n-a) : ℝ[X])).coeff b =
      (n.choose b : ℝ) * (((1-X)^b * (1+X)^(n-b) : ℝ[X])).coeff a := by
  classical
  let L (i : ℕ) := (univ : Finset (Fin n)).powersetCard i
  have count (i j : ℕ) :
      (∑ S ∈ L i, ∑ T ∈ L j, (-1 : ℝ) ^ (T ∩ S).card) =
        (n.choose i : ℝ) * (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
    calc
      _ = ∑ _S ∈ L i, (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
        apply Finset.sum_congr rfl
        intro S hS
        have hcard : S.card = i := (Finset.mem_powersetCard.mp hS).2
        simpa [L, hcard] using signed_level_sum univ S (subset_univ _) j
      _ = _ := by simp [L, Finset.card_powersetCard]
  rw [← count a b, Finset.sum_comm, ← count b a]
  simp only [Finset.inter_comm]

private theorem balanced_level_coeff (n j : ℕ) (hj : j ≤ n) :
    (((1 - X) ^ n * (1 + X) ^ n : ℝ[X])).coeff (2*j) =
      (-1 : ℝ)^j * n.choose j := by
  have expand :
      ((1 - X) ^ n * (1 + X) ^ n : ℝ[X]) =
        ∑ k ∈ range (n+1), C ((-1 : ℝ)^k * n.choose k) * X^(2*k) := by
    rw [← mul_pow, show (1-X)*(1+X) = C (-1 : ℝ)*X^2+1 by simp; ring, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mul_pow, ← map_pow, ← pow_mul, one_pow, mul_one, map_mul, C_eq_natCast]
    ring
  rw [expand, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
  · intro k _ hne
    have h : 2*k ≠ 2*j := by omega
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp [h, Ne.symm h]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

/-- The signed double-count at the middle level, including its sign. -/
theorem signed_middle_coefficient (n j : ℕ) (hj : j ≤ n) :
    ((2*n).choose (2*j) : ℝ) *
      (((1-X)^(2*j) * (1+X)^(2*n-2*j) : ℝ[X])).coeff n =
      (n.centralBinom : ℝ) * ((-1 : ℝ)^j * n.choose j) := by
  rw [signed_level_reciprocity, show 2*n-n= n by omega, balanced_level_coeff n j hj]
  rfl

/-- Sum over the four choices of two distinguished signs. The remaining
signed coordinate sum is even in the application to equation (36). -/
theorem abs_two_sign_difference (v : ℤ) :
    |2 * (v : ℝ) + 2| + |2 * (v : ℝ) - 2| - 2 * |2 * (v : ℝ)| =
      if v = 0 then 4 else 0 := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · have hv : (v : ℝ) ≤ -1 := by exact_mod_cast (by omega : v ≤ -1)
    rw [if_neg h.ne, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · norm_num
  · have hv : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    rw [if_neg h.ne', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring

/-- The full, unnormalized Walsh sum of the absolute sign sum. The subsets
`T` are the negative coordinates and `S` specifies the character. -/
def absoluteSignSum {ι : Type*} [DecidableEq ι] (V S : Finset ι) : ℝ :=
  ∑ T ∈ V.powerset, |(V.card : ℝ) - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S).card

theorem absoluteSignSum_remove_pair {ι : Type*} [DecidableEq ι] (V S : Finset ι)
    (i j : ι) (hi : i ∉ V) (hj : j ∉ V) (hij : i ≠ j) (n : ℕ) (hV : V.card = 2*n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) =
      4 * ∑ T ∈ V.powersetCard n, (-1 : ℝ) ^ (T ∩ S).card := by
  classical
  let S' := insert i (insert j S)
  let f (T : Finset ι) := |2 * (n : ℝ) + 2 - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S').card
  have hi' : i ∉ insert j V := by simp [hij, hi]
  have hstart : absoluteSignSum (insert i (insert j V)) S' =
      ∑ T ∈ (insert i (insert j V)).powerset, f T := by
    simp only [absoluteSignSum, f, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj,
      hV, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring_nf
  have hlevel : V.powersetCard n = V.powerset.filter (fun T => T.card = n) := by
    ext T
    simp
  change absoluteSignSum _ S' = _
  rw [hstart, Finset.sum_powerset_insert hi', Finset.sum_powerset_insert hj,
    Finset.sum_powerset_insert hj, hlevel, Finset.sum_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hiT : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
  have hjT : j ∉ T := fun h => hj ((Finset.mem_powerset.mp hT) h)
  have hiJT : i ∉ insert j T := by simp [hij, hiT]
  have hinter : T ∩ S' = T ∩ S := by
    rw [show S' = insert i (insert j S) by rfl, Finset.inter_insert_of_notMem hiT,
      Finset.inter_insert_of_notMem hjT]
  have hiS : i ∈ S' := by simp [S']
  have hjS : j ∈ S' := by simp [S']
  have hiIT : i ∉ T ∩ S := fun h => hiT (Finset.mem_inter.mp h).1
  have hjIT : j ∉ T ∩ S := fun h => hjT (Finset.mem_inter.mp h).1
  have hiJI : i ∉ insert j (T ∩ S) := by simp [hij, hiIT]
  simp only [f, Finset.insert_inter_of_mem hiS, Finset.insert_inter_of_mem hjS, hinter,
    Finset.card_insert_of_notMem hiT, Finset.card_insert_of_notMem hjT,
    Finset.card_insert_of_notMem hiJT, Finset.card_insert_of_notMem hiIT,
    Finset.card_insert_of_notMem hjIT, Finset.card_insert_of_notMem hiJI,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hdiff := abs_two_sign_difference ((n : ℤ) - (T.card : ℤ))
  push_cast at hdiff
  by_cases heq : T.card = n
  · subst n
    simp
    ring_nf
    norm_num
    ring
  · have hne : (n : ℤ) - (T.card : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at hdiff
    rw [if_neg heq, mul_zero]
    have hmul := congrArg (fun t : ℝ => t * (-1 : ℝ) ^ (T ∩ S).card) hdiff
    ring_nf at hmul ⊢
    linarith only [hmul]

private theorem central_choose_identity (n j : ℕ) (hj : j ≤ n) :
    (n.centralBinom : ℝ) * (n.choose j : ℝ)^2 =
      ((2*n).choose (2*j) : ℝ) * j.centralBinom * (n-j).centralBinom := by
  have hchoose (a b : ℕ) (h : b ≤ a) :
      (a.choose b : ℝ) = a.factorial / ((b.factorial : ℝ) * (a-b).factorial) := by
    apply (eq_div_iff (by positivity)).2
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  simp only [Nat.centralBinom, hchoose _ _ (show n ≤ 2*n by omega), hchoose n j hj,
    hchoose _ _ (show 2*j ≤ 2*n by omega), hchoose _ _ (show j ≤ 2*j by omega),
    hchoose _ _ (show n-j ≤ 2*(n-j) by omega), show 2*n-n= n by omega,
    show 2*j-j= j by omega, show 2*n-2*j=2*(n-j) by omega,
    show 2*(n-j)-(n-j)= n-j by omega]
  field_simp
  <;> ring

/-- Equation (36) for a nonconstant even character, on the full cube.
Two of its distinguished coordinates are displayed explicitly. -/
theorem absoluteSignSum_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S : Finset ι) (hS : S ⊆ V) (i j : ι) (hi : i ∉ V) (hj : j ∉ V)
    (hij : i ≠ j) (n l : ℕ) (hV : V.card = 2*n) (hL : S.card = 2*l) (hl : l ≤ n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) /
        ((2 * (n : ℝ) + 2) * 2 ^ (2*n+2)) =
      (-1 : ℝ) ^ l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2 * (n : ℝ) + 2) * n.choose l) := by
  rw [absoluteSignSum_remove_pair V S i j hi hj hij n hV,
    signed_level_sum V S hS n, hV, hL]
  have hc := signed_middle_coefficient n l hl
  have hbin := central_choose_identity n l hl
  have hlarge : (0 : ℝ) < (2*n).choose (2*l) := by exact_mod_cast Nat.choose_pos (by omega : 2*l ≤ 2*n)
  have hchoose : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hl
  have hp : (2 : ℝ) ^ (2*n+2) = 4 * 4^l * 4^(n-l) := by
    rw [show 2*n+2=2*(n+1) by omega, pow_mul, show (2 : ℝ)^2=4 by norm_num,
      pow_succ, mul_assoc 4, ← pow_add,
      show l + (n-l) = n by omega]
    ring
  rw [hp]
  unfold normalizedCentralBinom
  field_simp
  apply mul_left_cancel₀ hlarge.ne'
  linear_combination (n.choose l : ℝ) * hc + (-1 : ℝ)^l * hbin

/-- Every nonconstant even character has the coefficient given by (36). -/
theorem full_cube_coefficient (n l : ℕ) (S : Finset (Fin (2*n+2))) (hs : S.card = 2*l+2) :
    absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2)) =
      (-1 : ℝ)^l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2*(n:ℝ)+2)*n.choose l) := by
  classical
  have hcard : S.card ≤ 2*n+2 := by simpa using card_le_univ S
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let V := ((univ : Finset (Fin (2*n+2))).erase i).erase j
  let T := (S.erase i).erase j
  have hiV : i ∉ V := by simp [V]
  have hjV : j ∉ V := by simp [V]
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hjU : j ∈ (univ : Finset (Fin (2*n+2))).erase i := by simp [Ne.symm hij]
  have hV : V.card = 2*n := by
    simp [V, card_erase_of_mem hjU, card_erase_of_mem (mem_univ i)]
  have hT : T.card = 2*l := by simp [T, card_erase_of_mem hj', card_erase_of_mem hi, hs]
  have hTU : T ⊆ V := Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (subset_univ S))
  have h := absoluteSignSum_coefficient V T hTU i j hiV hjV hij n l hV hT (by omega)
  simpa only [V, T, insert_erase hjU, insert_erase (mem_univ i), insert_erase hj', insert_erase hi] using h

private theorem absoluteSignSum_le_constant {ι : Type*} [DecidableEq ι] (V S : Finset ι) :
    |absoluteSignSum V S| ≤ absoluteSignSum V ∅ := by
  unfold absoluteSignSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun T _ => by simp [abs_mul]

theorem full_cube_eigenvalue_lower (n : ℕ) (S : Finset (Fin (2*n+2))) (he : Even S.card) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
  classical
  have hnonempty (T : Finset (Fin (2*n+2))) (l : ℕ) (hT : T.card = 2*l+2) :
      1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
        |absoluteSignSum univ T / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
    have hsize : T.card ≤ 2*n+2 := by simpa using card_le_univ T
    have h₁ := normalizedCentralBinom_pos l
    have h₂ := normalizedCentralBinom_pos (n-l)
    rw [full_cube_coefficient n l T hT, abs_div, abs_mul, abs_mul, abs_pow]
    simpa [abs_of_nonneg h₁.le, abs_of_nonneg h₂.le, abs_of_nonneg (by positivity :
      0 ≤ (2*(n:ℝ)+2) * n.choose l)] using projection_coefficient_lower n l (by omega)
  obtain ⟨m, hm⟩ := he
  cases m with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    let a : Fin (2*n+2) := ⟨0,by omega⟩
    let b : Fin (2*n+2) := ⟨1,by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change 0=1 at this; omega
    have h := hnonempty {a,b} 0 (by simp [hab])
    apply h.trans
    rw [hS, abs_div, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (absoluteSignSum_le_constant _ _).trans (le_abs_self _)
  | succ m => exact hnonempty S m (by omega)

/-- The set of negative coordinates of a Boolean sign vector. -/
def negativeCoords {d : ℕ} (s : PatternIndex d) : Finset (Fin d) :=
  univ.filter fun i => s i = true

private def negativeCoordsEquiv (d : ℕ) : PatternIndex d ≃ Finset (Fin d) where
  toFun := negativeCoords
  invFun S i := decide (i ∈ S)
  left_inv s := by funext i; simp [negativeCoords]
  right_inv S := by ext i; simp [negativeCoords]

private theorem signSum_eq_card {d : ℕ} (u : PatternIndex d) :
    (∑ i, walshBit true (u i)) = (d : ℝ) - 2 * (negativeCoords u).card := by
  have h (i : Fin d) : walshBit true (u i) =
      if i ∈ negativeCoords u then (-1:ℝ) else 1 := by
    cases hu : u i <;> simp [negativeCoords, hu, walshBit]
  simp_rw [h]
  rw [Finset.sum_ite]
  have hc : (negativeCoords u).card ≤ d := by simpa using card_le_univ (negativeCoords u)
  simp only [filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
    mul_one, mul_neg, card_sdiff_of_subset (subset_univ _), Nat.cast_sub hc, card_univ, Fintype.card_fin]
  ring

private theorem walshCharacter_eq_inter {d : ℕ} (s u : PatternIndex d) :
    walshCharacter s u = (-1 : ℝ)^((negativeCoords u ∩ negativeCoords s).card) := by
  have h (i : Fin d) : walshBit (s i) (u i) =
      if i ∈ negativeCoords u ∩ negativeCoords s then (-1:ℝ) else 1 := by
    cases hu : u i <;> cases hs : s i <;> simp [negativeCoords, hu, hs, walshBit]
  simp only [walshCharacter, h, Fintype.prod_ite_mem, Finset.prod_const]

theorem fullSignSum_walsh {d : ℕ} (s : PatternIndex d) :
    (∑ u : PatternIndex d, |∑ i, walshBit true (u i)| * walshCharacter s u) =
    absoluteSignSum univ (negativeCoords s) := by
  simp_rw [signSum_eq_card, walshCharacter_eq_inter]
  unfold absoluteSignSum
  rw [Finset.powerset_univ]
  simp only [card_univ, Fintype.card_fin]
  exact (negativeCoordsEquiv d).sum_comp (fun T : Finset (Fin d) =>
    |(d : ℝ) - 2 * T.card| * (-1 : ℝ)^(T ∩ negativeCoords s).card)

private def parityBit {r : ℕ} (s : PatternIndex r) : Bool :=
  if Even (negativeCoords s).card then false else true

private theorem extended_level_even {r : ℕ} (s : PatternIndex r) :
    Even (negativeCoords (Fin.cons (parityBit s) s)).card := by
  have hcard {k : ℕ} (u : PatternIndex k) :
      (negativeCoords u).card = ∑ i, (if u i = true then 1 else 0 : ℕ) := by
    simp [negativeCoords]
  rw [hcard, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← hcard]
  by_cases h : Even (negativeCoords s).card
  · simpa [parityBit, h]
  · simpa [parityBit, h, Nat.even_iff] using (show ((1 + (negativeCoords s).card) % 2 = 0) by
      rw [Nat.even_iff] at h; omega)

private theorem signSum_cons {r : ℕ} (a : Bool) (u : PatternIndex r) :
    (∑ i, walshBit true ((Fin.cons a u : PatternIndex (r+1)) i)) = walshBit true a + ∑ i, walshBit true (u i) := by
  rw [Fin.sum_univ_succ]
  simp

private theorem character_cons {r : ℕ} (a b : Bool) (s u : PatternIndex r) :
    walshCharacter (Fin.cons a s) (Fin.cons b u) = walshBit a b * walshCharacter s u := by
  simp [walshCharacter, Fin.prod_univ_succ]

/-- Splitting off the first sign takes the antipodal quotient. An even
character has the same value on both representatives, accounting for two. -/
theorem projection_full_cube_sum (r : ℕ) (s : PatternIndex r) :
    absoluteSignSum univ (negativeCoords (Fin.cons (parityBit s) s)) =
      2 * ∑ u : PatternIndex r, |1 + ∑ i, walshBit true (u i)| * walshCharacter s u := by
  let f (a : Bool) (u : PatternIndex r) :=
    |walshBit true a + ∑ i, walshBit true (u i)| * (walshBit (parityBit s) a * walshCharacter s u)
  let ones : PatternIndex r := fun _ => true
  have hsum (u : PatternIndex r) : (∑ i, walshBit true ((cubeXor ones u) i)) =
      -(∑ i, walshBit true (u i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases h : u i <;> simp [cubeXor, ones, walshBit, h]
  have hsign : walshBit (parityBit s) true = walshCharacter s ones := by
    rw [walshCharacter_eq_inter]
    have hall : negativeCoords ones = univ := by ext i; simp [negativeCoords, ones]
    rw [hall, univ_inter, neg_one_pow_eq_ite]
    by_cases h : Even (negativeCoords s).card <;> simp [parityBit, h, walshBit]
  have hsquare : walshCharacter s ones ^ 2 = 1 := by
    rw [← hsign]; cases parityBit s <;> norm_num [walshBit]
  have hflip (u : PatternIndex r) : f true (cubeXor ones u) = f false u := by
    dsimp only [f]
    rw [hsum, walshCharacter_xor, hsign, show walshBit true true = -1 by rfl,
      show walshBit true false = 1 by rfl,
      show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]
    rw [show (-1 : ℝ) + -(∑ i, walshBit true (u i)) = -(1 + ∑ i, walshBit true (u i)) by ring, abs_neg]
    linear_combination |1 + ∑ i, walshBit true (u i)| * walshCharacter s u * hsquare
  have heq : (∑ u, f true u) = ∑ u, f false u := by
    calc
      _ = ∑ u, f true (cubeXor ones u) := ((cubeXorEquiv ones).sum_comp (f true)).symm
      _ = _ := Finset.sum_congr rfl fun u _ => hflip u
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Bool)
  let g (u : PatternIndex (r+1)) := |∑ i, walshBit true (u i)| *
    walshCharacter (Fin.cons (parityBit s) s) u
  have hcons (p : Bool × PatternIndex r) : g (e p) = f p.1 p.2 := by
    change |∑ i, walshBit true ((Fin.cons p.1 p.2 : PatternIndex (r+1)) i)| *
      walshCharacter (Fin.cons (parityBit s) s) (Fin.cons p.1 p.2) = _
    rw [signSum_cons, character_cons]
  calc
    _ = ∑ u, g u := (fullSignSum_walsh (Fin.cons (parityBit s) s)).symm
    _ = ∑ p, g (e p) := (e.sum_comp g).symm
    _ = ∑ p : Bool × PatternIndex r, f p.1 p.2 := Finset.sum_congr rfl fun p _ => hcons p
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, heq, two_mul]
      simp only [f, show walshBit true false = 1 by rfl,
        show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]

/-- Every eigenvalue of the normalized absolute projection matrix on G
has magnitude at least `1/(4 sqrt(N d³))`. -/
theorem projection_walsh_eigenvalue_lower (n : ℕ) (s : PatternIndex (2*n+1)) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |(∑ u : PatternIndex (2*n+1), projectionCubeKernel (2*n+1) u * walshCharacter s u) /
        (2:ℝ)^(2*n+1)| := by
  have h := full_cube_eigenvalue_lower n _ (extended_level_even s)
  rw [projection_full_cube_sum] at h
  have hd : (((2*n+1+1 : ℕ) : ℝ)) = 2*(n:ℝ)+2 := by push_cast; ring
  have hk (u : PatternIndex (2*n+1)) : projectionCubeKernel _ u =
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) := by
    rw [projectionCubeKernel, abs_div, hd, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+2)]
  simp_rw [hk]
  have rearrange (u : PatternIndex (2*n+1)) :
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) * walshCharacter s u =
        (|1 + ∑ i, walshBit true (u i)| * walshCharacter s u) / (2*(n:ℝ)+2) := by ring
  simp_rw [rearrange]
  rw [← Finset.sum_div]
  have heq (a : ℝ) : a/(2*(n:ℝ)+2)/2^(2*n+1) =
      2*a/((2*(n:ℝ)+2)*2^(2*n+2)) := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, pow_succ]
    field_simp
    <;> ring
  rwa [heq]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
open Finset
namespace CapacitatedCoresets

/-- A normalized sign sum before division by the square root of the dimension. -/
private def affineSignSum {r : ℕ} (a : ℝ) (v : Fin r → ℝ) (u : PatternIndex r) :=
  a + ∑ i, cubeSign (u i) * v i

private theorem average_cons (r : ℕ) (f : PatternIndex (r+1) → ℝ) :
    average f = (average (fun u => f (Fin.cons false u)) +
      average (fun u => f (Fin.cons true u))) / 2 := by
  unfold average
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
  change ((∑ u, f (Fin.cons true u)) + ∑ u, f (Fin.cons false u)) / (2:ℝ)^(r+1) = _
  rw [pow_succ]
  field_simp
  <;> ring

private theorem affineSignSum_cons {r : ℕ} (a : ℝ) (v : Fin (r+1) → ℝ)
    (b : Bool) (u : PatternIndex r) :
    affineSignSum a v (Fin.cons b u) = affineSignSum (a + cubeSign b * v 0) (fun i => v i.succ) u := by
  unfold affineSignSum
  rw [Fin.sum_univ_succ]
  simp [add_assoc]

theorem sign_sum_second_moment (r : ℕ) (a : ℝ) (v : Fin r → ℝ) :
    average (fun u => (affineSignSum a v u)^2) = a^2 + normSq v := by
  induction r generalizing a with
  | zero => simp [affineSignSum, normSq, dot]
  | succ r ih =>
    rw [average_cons]
    simp_rw [affineSignSum_cons]
    rw [ih, ih]
    simp only [normSq, dot, Fin.sum_univ_succ (n := r) (fun i => v i * v i)]
    norm_num [cubeSign]
    <;> ring

theorem sign_sum_fourth_moment (r : ℕ) (a : ℝ) (v : Fin r → ℝ) :
    average (fun u => (affineSignSum a v u)^4) ≤
      a^4 + 6*a^2*normSq v + 3*(normSq v)^2 := by
  induction r generalizing a with
  | zero => simp [affineSignSum, normSq, dot]
  | succ r ih =>
    rw [average_cons]
    simp_rw [affineSignSum_cons]
    have h₁ := ih (a + cubeSign false * v 0) (fun i => v i.succ)
    have h₂ := ih (a + cubeSign true * v 0) (fun i => v i.succ)
    have hs : normSq v = (v 0)^2 + normSq (fun i : Fin r => v i.succ) := by
      simp only [normSq, dot, Fin.sum_univ_succ (n := r) (fun i => v i*v i), pow_two]
    rw [hs]
    norm_num [cubeSign] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂, sq_nonneg ((v 0)^2)]

private theorem cubeRep_dot_affine {r : ℕ} (u : PatternIndex r) (y : Euclidean (r+1)) :
    dot (cubeRep r u) y = affineSignSum (y 0) (fun i => y i.succ) u / Real.sqrt ((r+1:ℕ):ℝ) := by
  unfold dot cubeRep affineSignSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← add_div]
  ring

private theorem average_scale {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → ℝ) :
    average (fun i => a*f i) = a * average f := by
  unfold average
  rw [← Finset.mul_sum]
  ring

/-- The finite second- and fourth-moment argument used to bound the radius
of each list before discretizing its entries. -/
theorem mean_abs_of_moments {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (V : ℝ)
    (hV : 0 ≤ V) (h₂ : average (fun i => f i ^ 2) = V)
    (h₄ : average (fun i => f i ^ 4) ≤ 3 * V^2) :
    Real.sqrt V / Real.sqrt 3 ≤ average (fun i => |f i|) ∧
    average (fun i => |f i|) ≤ Real.sqrt V := by
  let E := average (fun i => |f i|)
  have hE : 0 ≤ E := average_nonneg fun i => abs_nonneg _
  have hmean : E^2 ≤ V := by
    have hv := average_nonneg (f := fun i => (|f i| - E)^2) (fun i => sq_nonneg _)
    have hpoint (i : ι) : (|f i| - E)^2 = f i^2 + ((-2*E)*|f i| + E^2) := by
      nlinarith only [sq_abs (f i)]
    simp_rw [hpoint] at hv
    rw [average_add, average_add, average_scale, average_const, h₂] at hv
    change 0 ≤ V + (-2*E*E + E^2) at hv
    linarith
  refine ⟨?_, (Real.le_sqrt hE hV).2 hmean⟩
  by_cases hz : V = 0
  · simpa [hz] using hE
  have hvpos := lt_of_le_of_ne hV (Ne.symm hz)
  let s := Real.sqrt V
  let c := Real.sqrt 3 * s
  have hs : 0 < s := Real.sqrt_pos.2 hvpos
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 (by norm_num)) hs
  have hs₂ : s ^2 = V := Real.sq_sqrt hV
  have hthree : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  have hc₂ : c^2 = 3*V := by simp only [c, mul_pow, hthree, hs₂]
  have hp (i : ι) : 0 ≤ f i^4 + ((-3*c^2)*f i^2 + 2*c^3*|f i|) := by
    have := mul_nonneg (mul_nonneg (abs_nonneg (f i)) (sq_nonneg (|f i|-c)))
      (show 0 ≤ |f i|+2*c by positivity)
    have h := sq_abs (f i)
    have h' := congrArg (fun t : ℝ => t^2) h
    nlinarith only [this, h, h', congrArg (fun t:ℝ => t*c^2) h]
  have ha := average_nonneg hp
  rw [average_add, average_add, average_scale, average_scale, h₂] at ha
  change 0 ≤ average (fun i => f i^4) + (-3*c^2*V + 2*c^3*E) at ha
  have hlow : V ≤ c*E := by
    apply le_of_mul_le_mul_left (a := 6*V) _ (by positivity)
    nlinarith only [ha, h₄, congrArg (fun x : ℝ => x*V) hc₂,
      congrArg (fun x:ℝ => x*c*E) hc₂]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  apply le_of_mul_le_mul_left (a := s) _ hs
  dsimp only [c] at hlow
  nlinarith only [hlow, hs₂]

/-- The first absolute moment of a normalized arbitrary projection on G. -/
theorem average_abs_projection_bounds (r : ℕ) (y : Euclidean (r+1)) :
    Real.sqrt (normSq y) / (Real.sqrt 3 * Real.sqrt ((r+1:ℕ):ℝ)) ≤
      average (fun u => absProjection (cubeRep r u) y) ∧
    average (fun u => absProjection (cubeRep r u) y) ≤
      Real.sqrt (normSq y) / Real.sqrt ((r+1:ℕ):ℝ) := by
  let a := y 0
  let v (i : Fin r) := y i.succ
  have hV : normSq y = a^2 + normSq v := by
    unfold normSq dot
    rw [Fin.sum_univ_succ]
    simp [a,v,pow_two]
  have h₂ := sign_sum_second_moment r a v
  rw [← hV] at h₂
  have h₄ := sign_sum_fourth_moment r a v
  have h₄' : average (fun u => affineSignSum a v u ^4) ≤ 3*(normSq y)^2 := by
    rw [hV]
    nlinarith only [h₄, sq_nonneg (a^2)]
  have hm := mean_abs_of_moments _ _ (normSq_nonneg y) h₂ h₄'
  let d := Real.sqrt ((r+1:ℕ):ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hup (u : PatternIndex r) : absProjection (cubeRep r u) y = d⁻¹ * |affineSignSum a v u| := by
    rw [absProjection, cubeRep_dot_affine, abs_div, abs_of_pos hd]; ring
  simp_rw [hup]
  rw [average_scale]
  change Real.sqrt (normSq y) / (Real.sqrt 3 * d) ≤ _ ∧ _ ≤ Real.sqrt (normSq y) / d
  constructor
  · calc
      _ = (Real.sqrt (normSq y)/Real.sqrt 3) / d := by ring
      _ ≤ _ := by simpa only [div_eq_inv_mul] using div_le_div_of_nonneg_right hm.1 hd.le
  · simpa only [div_eq_inv_mul] using (div_le_div_of_nonneg_right hm.2 hd.le)

private theorem average_commute {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    average (fun i => average (f i)) = average (fun j => average (fun i => f i j)) := by
  unfold average
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem projectionTarget_mean_le (r : ℕ) (w : PatternIndex r → ℚ) (hw : ∀ i, (w i : ℝ) ≤ 2)
    (hw₀ : ∀ i, 0 ≤ (w i : ℝ)) :
    average (projectionTarget r w) ≤ 2 / Real.sqrt ((r+1:ℕ):ℝ) := by
  unfold projectionTarget
  rw [average_commute (fun u x => (w x : ℝ) * absProjection (cubeRep r u) (cubeRep r x))]
  calc
    _ ≤ average (fun _ : PatternIndex r => 2 / Real.sqrt ((r+1:ℕ):ℝ)) := average_mono (by
      intro x
      rw [average_scale]
      have h := (average_abs_projection_bounds r (cubeRep r x)).2
      rw [cubeRep_normSq, Real.sqrt_one] at h
      calc
        _ ≤ 2 * (1/Real.sqrt ((r+1:ℕ):ℝ)) := mul_le_mul (hw x) h
          (average_nonneg (fun _ => abs_nonneg _)) (by norm_num)
        _ = _ := by ring)
    _ = _ := average_const _

/-- Every list within the net-test precision lies in the radius-ten ball
in the sum of Euclidean norms, independently of its length. -/
theorem approximating_list_radius (r m : ℕ) (y : Fin m → Euclidean (r+1))
    (w : PatternIndex r → ℚ) (hw : ∀ i, 0 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2) (ρ : ℝ)
    (hρ : ρ ≤ 1/Real.sqrt ((r+1:ℕ):ℝ))
    (hnear : average (fun θ => |projectionTarget r w θ - sparseProjection r m y θ|) ≤ ρ) :
    ∑ j, Real.sqrt (normSq (y j)) ≤ 10 := by
  let d := Real.sqrt ((r+1:ℕ):ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have herr : average (sparseProjection r m y) ≤ average (projectionTarget r w) + ρ := by
    have h := average_mono (f := sparseProjection r m y)
      (g := fun θ => projectionTarget r w θ + |projectionTarget r w θ - sparseProjection r m y θ|)
      (fun θ => by linarith [neg_abs_le (projectionTarget r w θ - sparseProjection r m y θ)])
    rw [average_add] at h
    linarith
  have hmean := projectionTarget_mean_le r w (fun i => (hw i).2) (fun i => (hw i).1)
  have hlow : (∑ j, Real.sqrt (normSq (y j))) / (Real.sqrt 3 * d) ≤ average (sparseProjection r m y) := by
    unfold sparseProjection
    rw [average_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (average_abs_projection_bounds r (y j)).1
  have htotal : average (sparseProjection r m y) ≤ 3 / d := by
    calc
      _ ≤ average (projectionTarget r w) + ρ := herr
      _ ≤ 2/d + 1/d := add_le_add hmean hρ
      _ = _ := by ring
  have h := (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hd)).1 (hlow.trans htotal)
  have heq : (3/d)*(Real.sqrt 3*d) = 3*Real.sqrt 3 := by field_simp
  rw [heq] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sq_nonneg (Real.sqrt 3 - 2)]

private theorem coordinate_abs_le_length {d : ℕ} (y : Euclidean d) (i : Fin d) :
    |y i| ≤ Real.sqrt (normSq y) := by
  apply (Real.le_sqrt (abs_nonneg _) (normSq_nonneg _)).2
  rw [sq_abs, pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)

private theorem projection_grid_error {d : ℕ} (θ u v : Euclidean d) (δ : ℝ)
    (hθ : normSq θ = 1) (h : ∀ i, |u i-v i| ≤ δ) :
    |absProjection θ u - absProjection θ v| ≤ (d:ℝ)*δ := by
  have hdiff : dot θ u - dot θ v = ∑ i, θ i * (u i-v i) := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [hdiff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 1*δ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [hθ] using coordinate_abs_le_length θ i) (h i)
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp

def projectionGrid (r m L : ℕ) (δ : ℝ) : Finset (PatternIndex r → ℝ) :=
  univ.image (fun g : Fin m → Fin (r+1) → Fin L =>
    sparseProjection r m (fun j i => -10 + ((g j i).val:ℝ)*δ))

theorem projectionGrid_card (r m L : ℕ) (δ : ℝ) :
    (projectionGrid r m L δ).card ≤ L ^ ((r+1)*m) := by
  classical
  unfold projectionGrid
  simpa [Fintype.card_fun, pow_mul] using (Finset.card_image_le
    (f := fun g : Fin m → Fin (r+1) → Fin L =>
      sparseProjection r m (fun j i => -10 + ((g j i).val:ℝ)*δ)) (s := univ))

theorem projectionGrid_covers (r m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (y : Fin m → Euclidean (r+1)) (hR : ∑ j, Real.sqrt (normSq (y j)) ≤ 10) :
    ∃ b ∈ projectionGrid r m (⌊20/δ⌋₊+1) δ, ∀ θ,
      |sparseProjection r m y θ-b θ| ≤ (m:ℝ) * (r+1:ℕ) * δ := by
  classical
  have hcoord (j : Fin m) (i : Fin (r+1)) : |y j i| ≤ 10 :=
    ((coordinate_abs_le_length (y j) i).trans (Finset.single_le_sum
      (fun k _ => Real.sqrt_nonneg (normSq (y k))) (Finset.mem_univ j))).trans hR
  let g (j : Fin m) (i : Fin (r+1)) : Fin (⌊20/δ⌋₊+1) :=
    ⟨⌊(y j i+10)/δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcoord j i)).2]) hδ.le))⟩
  let v (j : Fin m) (i : Fin (r+1)) := -10 + ((g j i).val:ℝ)*δ
  have hdiff (j : Fin m) (i : Fin (r+1)) : |y j i-v j i| ≤ δ := by
    have hlow : 0 ≤ (y j i+10)/δ := div_nonneg (by linarith [(abs_le.mp (hcoord j i)).1]) hδ.le
    have hlo := (le_div_iff₀ hδ).1 (Nat.floor_le hlow)
    have hhi := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((y j i+10)/δ))
    dsimp only [v, g]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨sparseProjection r m v, Finset.mem_image.mpr ⟨g, mem_univ _, rfl⟩, ?_⟩
  intro θ
  unfold sparseProjection
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin m, ((r+1:ℕ):ℝ)*δ := Finset.sum_le_sum fun j _ =>
      projection_grid_error _ _ _ δ (cubeRep_normSq r θ) (hdiff j)
    _ = _ := by simp; ring

theorem sparseProjection_pad {r m M : ℕ} (hm : m ≤ M) (y : Fin m → Euclidean (r+1)) :
    ∃ v : Fin M → Euclidean (r+1), sparseProjection r M v = sparseProjection r m y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Fin.addCases y (fun _ : Fin k => 0), ?_⟩
  funext θ
  simp [sparseProjection, Fin.sum_univ_add, absProjection, dot]

private theorem net_mean_triangle {r : ℕ} (t a b : PatternIndex r → ℝ) (ρ e : ℝ)
    (ha : average (fun i => |t i-a i|) ≤ ρ) (hb : ∀ i, |a i-b i| ≤ e) :
    average (fun i => |t i-b i|) ≤ ρ+e := by
  have h := average_mono (f := fun i => |t i-b i|) (g := fun i => |t i-a i|+e)
    (fun i => (abs_sub_le _ (a i) _).trans (add_le_add_right (hb i) _))
  rw [average_add, average_const] at h
  linarith

def projectionSigma (r : ℕ) : ℝ := 1 / (4 * Real.sqrt ((2:ℝ)^r * ((r+1:ℕ):ℝ)^3))
def projectionPrecision (r : ℕ) : ℝ := projectionSigma r / 100
def projectionListSize (r : ℕ) : ℕ := ⌊(1/1000:ℝ) * 2^r / ((r+1:ℕ):ℝ)^2⌋₊
def projectionMesh (r : ℕ) : ℝ :=
  projectionPrecision r / (8 * ((projectionListSize r : ℝ) + 1) * (r+1:ℕ))

theorem projectionPrecision_pos (r : ℕ) : 0 < projectionPrecision r := by
  unfold projectionPrecision projectionSigma
  positivity

theorem projectionPrecision_le_radius (r : ℕ) :
    projectionPrecision r ≤ 1/Real.sqrt ((r+1:ℕ):ℝ) := by
  let d : ℝ := (r+1:ℕ)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (by omega : 1 ≤ r+1)
  have hv : d ≤ 2^r*d^3 := calc
    d ≤ d^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d*(d+1) by positivity)]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hs := Real.sqrt_le_sqrt hv
  change 1 / (4*Real.sqrt (2^r*d^3)) / 100 ≤ 1/Real.sqrt d
  have h₁ : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have h₂ := h₁.trans_le hs
  field_simp
  linarith

private theorem list_size_upper (r : ℕ) :
    (projectionListSize r:ℝ) * ((r+1:ℕ):ℝ)^2 ≤ (2:ℝ)^r/1000 := by
  have h : (projectionListSize r:ℝ) ≤ (1/1000:ℝ)*2^r/((r+1:ℕ):ℝ)^2 :=
    Nat.floor_le (by positivity)
  have h' := (le_div_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ)^2)).1 h
  linarith

set_option maxHeartbeats 600000 in
theorem projectionGrid_small (r : ℕ) :
    (projectionGrid r (projectionListSize r) (⌊20/projectionMesh r⌋₊+1)
      (projectionMesh r)).card ≤ 2^(2^r) := by
  let d := r+1
  let m := projectionListSize r
  let δ := projectionMesh r
  let ρ := projectionPrecision r
  let P := (2:ℝ)^d
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega : 1 ≤ d)
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hρ : 0 < ρ := projectionPrecision_pos _
  have hδ : 0 < δ := by change 0 < ρ / (8*((m:ℝ)+1)*d); positivity
  have hdim : (d:ℝ) ≤ P := by dsimp [P]; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hN : (2:ℝ)^r ≤ P := pow_le_pow_right₀ (by norm_num) (by dsimp [d]; omega)
  have hsize := list_size_upper r
  change (m:ℝ)*(d:ℝ)^2 ≤ (2:ℝ)^r/1000 at hsize
  have hmp : (m:ℝ) ≤ P := by
    have hm₁ : (m:ℝ) ≤ m*(d:ℝ)^2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hd)
    linarith
  have hroot : Real.sqrt ((2:ℝ)^r * (d:ℝ)^3) ≤ P^2 := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      _ ≤ P * P^3 := mul_le_mul hN (pow_le_pow_left₀ (by positivity) hdim _) (by positivity) (by positivity)
      _ = _ := by ring
  have hinv : 1/ρ ≤ 400*P^2 := by
    change 1/(1/(4*Real.sqrt ((2:ℝ)^r*(d:ℝ)^3))/100) ≤ _
    simp only [one_div, div_eq_mul_inv, mul_inv_rev, inv_inv]
    linarith
  have hL : ⌊20/δ⌋₊+1 ≤ 2^(32*d) := by
    have hf := Nat.floor_le (show 0 ≤ 20/δ by positivity)
    have heq : 20/δ = (160*((m:ℝ)+1)*(d:ℝ))*(1/ρ) := by
      change 20/(ρ/(8*((m:ℝ)+1)*d)) = _
      field_simp
      <;> ring
    have h₁ : 20/δ ≤ (160*(2*P)*P)*(400*P^2) := by
      rw [heq]
      gcongr
      linarith
    have hP₄ : 1 ≤ P^4 := one_le_pow₀ hP
    have hf' : ((⌊20/δ⌋₊:ℕ):ℝ)+1 ≤ (2:ℝ)^(17+4*d) := by
      rw [pow_add, mul_comm 4 d, pow_mul]
      change _ ≤ 2^17*P^4
      nlinarith only [h₁, hf, hP₄]
    have hn : ⌊20/δ⌋₊+1 ≤ 2^(17+4*d) := by exact_mod_cast hf'
    exact hn.trans (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  have hexp : (32*d)*(d*m) ≤ 2^r := by
    have hn : 1000*(m:ℝ)*(d:ℝ)^2 ≤ (2:ℝ)^r := by linarith only [hsize]
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (d:ℝ))
    exact_mod_cast (by linarith only [hn,hp] : (32*(d:ℝ))*((d:ℝ)*m) ≤ (2:ℝ)^r)
  apply (projectionGrid_card _ _ _ _).trans
  change (⌊20/δ⌋₊+1)^(d*m) ≤ _
  calc
    _ ≤ (2^(32*d))^(d*m) := Nat.pow_le_pow_left hL _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- Apply the net separation to any shorter list. Padding happens before
rounding, so a single finite cover suffices for all admissible list lengths. -/
theorem projection_hardness_of_net (r : ℕ) (w : PatternIndex r → ℚ)
    (hw : ∀ i, 1 < (w i:ℝ) ∧ (w i:ℝ) < 2)
    (hsep : ∀ b ∈ projectionGrid r (projectionListSize r) (⌊20/projectionMesh r⌋₊+1)
        (projectionMesh r),
      2*projectionPrecision r < average (fun θ => |projectionTarget r w θ-b θ|)) :
    ProjectionHardness r (1/1000) w := by
  intro m y hm
  have hN : (Fintype.card (PatternIndex r) : ℝ) = (2:ℝ)^r := by simp [pattern_card]
  rw [hN] at hm ⊢
  let M := projectionListSize r
  let ρ := projectionPrecision r
  let δ := projectionMesh r
  let d : ℝ := (r+1:ℕ)
  have hρ : 0 < ρ := projectionPrecision_pos r
  have hδ : 0 < δ := by change 0 < ρ/(8*((M:ℝ)+1)*d); dsimp only [d]; positivity
  have hM : m ≤ M := (Nat.le_floor hm)
  obtain ⟨v, hv⟩ := sparseProjection_pad hM y
  rw [← hv]
  by_contra! hbad
  have hs : 0 < Real.sqrt ((2:ℝ)^r * d^3) := by dsimp only [d]; positivity
  have hnear : average (fun θ => |projectionTarget r w θ-sparseProjection r M v θ|) ≤ ρ := by
    refine hbad.le.trans ?_
    change (1/1000) / Real.sqrt (2^r*d^3) ≤ (1/(4*Real.sqrt (2^r*d^3)))/100
    field_simp
    <;> linarith
  have hradius := approximating_list_radius r M v w
    (fun i => ⟨by linarith [(hw i).1], (hw i).2.le⟩) ρ (projectionPrecision_le_radius r) hnear
  obtain ⟨b, hb, hclose⟩ := projectionGrid_covers r M δ hδ v hradius
  have hmesh : (M:ℝ)*d*δ ≤ ρ := by
    change (M:ℝ)*d*(ρ/(8*((M:ℝ)+1)*d)) ≤ ρ
    have hd : 0 < d := by dsimp only [d]; positivity
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hρ.le, hρ.le]
  have hsmall := net_mean_triangle (projectionTarget r w) (sparseProjection r M v) b
    ρ ρ hnear (fun θ => (hclose θ).trans hmesh)
  exact (hsep b hb).not_ge (by simpa [two_mul] using hsmall)
end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Finset Set Matrix
namespace CapacitatedCoresets

/-- The norm on target vectors in the volume proof is the mean absolute coordinate. -/
private def errorBall {ι : Type*} [Fintype ι] (v : ι → ℝ) (r : ℝ) :=
  {x : ι → ℝ | average (fun i => |x i-v i|) ≤ r}

private theorem errorBall_volume_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume (errorBall v r) ≤ ENNReal.ofReal ((2 * Real.exp 1 * r)^Fintype.card ι) := by
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let B := {x : ι → ℝ | (∑ i, |x i|) ≤ r*N}
  have htrans : errorBall v r = (fun x => x + (-v)) ⁻¹' B := by
    ext x
    change (∑ i, |x i - v i|) / (N : ℝ) ≤ r ↔ ∑ i, |x i + -(v i)| ≤ r * N
    simp only [div_le_iff₀ hNR, sub_eq_add_neg]
  rw [htrans, measure_preimage_add_right]
  have hball := MeasureTheory.volume_sum_rpow_le (ι := ι) (p := 1) (by norm_num) (r*(N:ℝ))
  have hball' : volume B = (ENNReal.ofReal (r*N))^N * ENNReal.ofReal ((2:ℝ)^N / N.factorial) := by
    have hΓ : Real.Gamma (1+1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa [B, N, Real.Gamma_nat_eq_factorial, hΓ] using hball
  rw [hball', ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : (N:ℝ)^N ≤ (N.factorial:ℝ)*(Real.exp 1)^N := by
    have hh := (div_le_iff₀ (show 0 < (N.factorial : ℝ) by positivity)).1
      (Real.pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N)
    have hex : Real.exp (N:ℝ) = (Real.exp 1)^N := by simpa using Real.exp_nat_mul 1 N
    simpa only [hex, mul_comm] using hh
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))]
  calc
    _ = (2*r)^N * (N:ℝ)^N := by ring
    _ ≤ (2*r)^N * ((N.factorial:ℝ)*(Real.exp 1)^N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private def weightCube (ι : Type*) := Set.pi Set.univ (fun _ : ι => Set.Ioo (1:ℝ) 2)

private theorem weightCube_volume (ι : Type*) [Fintype ι] :
    volume (weightCube ι) = 1 := by
  rw [weightCube, Real.volume_pi_Ioo]
  norm_num

/-- A union of at most 2^N small closed balls cannot cover the image of
the open unit weight cube under a linear map with determinant at least σ^N. -/
theorem rational_weights_avoid_net {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Z : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hratio : 8 * Real.exp 1 * ρ < σ)
    (hdet : σ^(Fintype.card ι) ≤ |LinearMap.det Z|)
    (net : Finset (ι → ℝ)) (hnet : net.card ≤ 2^Fintype.card ι) :
    ∃ w : ι → ℚ, (∀ i, 1 < (w i : ℝ) ∧ (w i : ℝ) < 2) ∧
      ∀ b ∈ net, 2*ρ < average (fun i => |Z (fun j => (w j : ℝ)) i - b i|) := by
  classical
  let N := Fintype.card ι
  let U := ⋃ b ∈ net, errorBall b (2*ρ)
  have hU : volume U ≤ ENNReal.ofReal ((8 * Real.exp 1 * ρ)^N) := by
    calc
      _ ≤ ∑ b ∈ net, volume (errorBall b (2*ρ)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ net, ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        exact Finset.sum_le_sum fun b _ => errorBall_volume_le b _ (by positivity)
      _ = (net.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by simp
      _ ≤ (2:ℝ≥0∞)^N * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        gcongr
        exact_mod_cast hnet
      _ = _ := by
        rw [show (2:ℝ≥0∞)^N = ENNReal.ofReal ((2:ℝ)^N) by simp,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        ring
  have hZ : volume (Z '' weightCube ι) = ENNReal.ofReal |LinearMap.det Z| := by
    rw [Measure.addHaar_image_linearMap, weightCube_volume, mul_one]
  have hlt : volume U < volume (Z '' weightCube ι) := by
    rw [hZ]
    apply hU.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (pow_pos hσ _) hdet)).2
    exact (pow_lt_pow_left₀ hratio (by positivity) (Fintype.card_ne_zero)).trans_le hdet
  have hn : ¬ Z '' weightCube ι ⊆ U := fun h => hlt.not_ge (measure_mono h)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwU⟩ := Set.not_subset.mp hn
  let O := weightCube ι ∩ Z ⁻¹' Uᶜ
  have hopen : IsOpen O := by
    apply IsOpen.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    apply IsOpen.preimage Z.continuous_of_finiteDimensional
    apply isOpen_compl_iff.mpr
    apply net.finite_toSet.isClosed_biUnion
    intro b _
    apply isClosed_le _ continuous_const
    unfold average
    fun_prop
  have hd : DenseRange (fun w : ι → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w', hw'⟩ := hd.exists_mem_open hopen (show O.Nonempty from ⟨w, hw, hwU⟩)
  refine ⟨w', fun i => hw'.1 i (Set.mem_univ i), ?_⟩
  intro b hb
  apply lt_of_not_ge
  intro h
  exact hw'.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, h⟩⟩)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
open Finset Matrix
namespace CapacitatedCoresets

def projectionMatrix (r : ℕ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ x => absProjection (cubeRep r θ) (cubeRep r x) / (2:ℝ)^r

private def walshMatrix (r : ℕ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ s => walshCharacter s θ

def projectionEigenvalue (r : ℕ) (s : PatternIndex r) : ℝ :=
  (∑ u, projectionCubeKernel r u * walshCharacter s u) / (2 : ℝ)^r

theorem projectionMatrix_det (r : ℕ) :
    (projectionMatrix r).det = ∏ s, projectionEigenvalue r s := by
  classical
  let W := walshMatrix r
  have horth : W.transpose * W = Matrix.diagonal (fun _ : PatternIndex r => (2 : ℝ)^r) := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, walshMatrix,
      walsh_orthogonality, Matrix.diagonal_apply]
  have hW : W.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, hz, mul_zero, Matrix.det_diagonal] at he
    exact (ne_of_gt (Finset.prod_pos (fun _ _ => pow_pos (by norm_num : (0:ℝ)<2) r))) he.symm
  have heigen : projectionMatrix r * W = W * Matrix.diagonal (projectionEigenvalue r) := by
    ext θ s
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact projection_matrix_walsh_eigenidentity r s θ
  have he := congrArg Matrix.det heigen
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (Matrix.det W)] at he
  exact mul_right_cancel₀ hW he

/-- Volume scaling of the linear map from pattern weights to targets. -/
theorem projectionMatrix_abs_det_lower (n : ℕ) :
    (1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)))^(2^(2*n+1)) ≤
      |(projectionMatrix (2*n+1)).det| := by
  rw [projectionMatrix_det, Finset.abs_prod]
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (PatternIndex (2*n+1))))
    (f := fun _ => 1/(4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)))
    (fun _ _ => by positivity)
    (fun s _ => projection_walsh_eigenvalue_lower n s)
  simpa [projectionEigenvalue, pattern_card] using h

theorem projectionMatrix_target (r : ℕ) (w : PatternIndex r → ℚ) (θ : PatternIndex r) :
    (projectionMatrix r).mulVec (fun i => (w i:ℝ)) θ = projectionTarget r w θ := by
  unfold Matrix.mulVec dotProduct projectionMatrix projectionTarget average
  simp only [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Lemma 10.6, with one absolute constant for both sparsity and error. -/
theorem lemma10_6 : Lemma10_6Statement := by
  refine ⟨1/1000, by norm_num, 2, ?_⟩
  intro r he hd
  obtain ⟨k,hk⟩ := he
  cases k with
  | zero => omega
  | succ n =>
    have hr : r = 2*n+1 := by omega
    subst r
    let r := 2*n+1
    let Z := (projectionMatrix r).toLin'
    let δ := projectionMesh r
    let net := projectionGrid r (projectionListSize r) (⌊20/δ⌋₊+1) δ
    have hdim : ((r+1:ℕ):ℝ) = 2*(n:ℝ)+2 := by dsimp [r]; push_cast; ring
    have hdet : (projectionSigma r)^(Fintype.card (PatternIndex r)) ≤ |LinearMap.det Z| := by
      rw [LinearMap.det_toLin', pattern_card]
      unfold projectionSigma
      rw [hdim]
      exact projectionMatrix_abs_det_lower n
    have hσ : 0 < projectionSigma r := by unfold projectionSigma; positivity
    have hρ := projectionPrecision_pos r
    have hratio : 8*Real.exp 1*projectionPrecision r < projectionSigma r := by
      unfold projectionPrecision
      nlinarith only [mul_lt_mul_of_pos_right Real.exp_one_lt_three hσ, hσ]
    have hcard : net.card ≤ 2^Fintype.card (PatternIndex r) := by
      rw [pattern_card]
      exact projectionGrid_small r
    obtain ⟨w, hw, havoid⟩ := rational_weights_avoid_net Z _ _ hσ hρ hratio hdet net hcard
    refine ⟨w, hw, projection_hardness_of_net r w hw ?_⟩
    intro b hb
    have h := havoid b hb
    simpa only [Z, Matrix.toLin'_apply, projectionMatrix_target] using h

end CapacitatedCoresets
end
end

end ProjectionLowerBoundProof
open ProjectionLowerBoundProof
open PriceCapacities.LowerBound
open CapacitatedCoresets
noncomputable section
namespace PatternConversion

private def u (b : Bool) : ℤˣ := if b then 1 else -1

private def idx (r : ℕ) : PatternIndex r ≃ PatternIdx (r + 1) where
  toFun s := ⟨Fin.cons 1 (fun j => u (s j)), by
    intro j hj
    have he : j = 0 := Fin.ext hj
    subst j
    rfl⟩
  invFun t := fun j => decide (t.1 j.succ = 1)
  left_inv s := by
    funext j
    cases h : s j <;> simp [Fin.cons_succ, u, h]
  right_inv t := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (t.2 0 rfl).symm
    · rcases Int.units_eq_one_or (t.1 j.succ) with h | h <;> simp [Fin.cons_succ, u, h]

private theorem coord {r : ℕ} (s : PatternIndex r) (j : Fin (r+1)) :
    patternVec ((idx r) s).1 j = cubeRep r s j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [patternVec, idx, sgn, cubeRep]
  · cases h : s j <;> simp [patternVec,idx,sgn,cubeRep,cubeSign,u,h]

private theorem proj {r : ℕ} (s : PatternIndex r) (v : EuclideanSpace ℝ (Fin (r+1))) :
    |inner ℝ (patternVec ((idx r) s).1) v| = absProjection (cubeRep r s) (fun j => v j) := by
  simp [PiLp.inner_apply,Real.inner_apply, absProjection,dot,coord,mul_comm]

private theorem target {r : ℕ} (w : PatternIndex r → ℚ) (s : PatternIndex r) :
    Phi (fun x => (w ((idx r).symm x) : ℝ)) (patternVec ((idx r) s).1) = projectionTarget r w s := by
  unfold Phi projectionTarget average
  rw [← (idx r).sum_comp]
  simp only [Equiv.symm_apply_apply,proj,coord,pattern_card,patternCount,Nat.add_sub_cancel,one_div,div_eq_inv_mul,mul_one]
end PatternConversion

open PatternConversion

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ d0 : ℕ, ∀ d : ℕ, Even d → d0 ≤ d →
      ∃ ω : PatternIdx d → ℝ, (∀ x, 1 < ω x ∧ ω x < 2) ∧
        ∀ m : ℕ, (m : ℝ) ≤ c * (patternCount d : ℝ) / (d : ℝ) ^ 2 →
          ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
            c / Real.sqrt ((patternCount d : ℝ) * (d : ℝ) ^ 3)
              ≤ (1 / (patternCount d : ℝ)) * ∑ θ : PatternIdx d,
                  |Phi ω (patternVec θ.1) - ∑ r, abs (inner ℝ (patternVec θ.1) (y r))| := by
  classical
  obtain ⟨c,hc,d₀,h⟩ := lemma10_6
  refine ⟨c,hc,max 1 d₀,?_⟩
  intro d hd hmin
  cases d with
  | zero => omega
  | succ r =>
    obtain ⟨w,hw,hp⟩ := h r hd (by omega)
    refine ⟨fun x => (w ((idx r).symm x) : ℝ), fun x => hw _, ?_⟩
    intro m hm y
    have H := hp m (fun i j => y i j) (by simpa [patternCount,pattern_card] using hm)
    rw [← (idx r).sum_comp]
    simpa only [target,Equiv.symm_apply_apply,proj,patternCount,pattern_card,Nat.add_sub_cancel,average,
      sparseProjection,one_div,div_eq_inv_mul,mul_one] using H
