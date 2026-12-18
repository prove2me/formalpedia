-- Prove2me | solution 1 for GongMSD.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:44:11.212502+00:00
-- url     : https://prove2.me/submissions/d0b358f9-6884-4812-9024-80de4717bab6

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace T36

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
lemma sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma sgn_add (u v : ZMod 2) : sgn (u + v) = sgn u * sgn v := by
  unfold sgn
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sgn_mul_self (u : ZMod 2) : sgn u * sgn u = 1 := by
  rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]

lemma sgn_ne_zero (u : ZMod 2) : sgn u ≠ 0 := by
  fin_cases u <;> simp [sgn]

lemma star_sgn (u : ZMod 2) : star (sgn u) = sgn u := by
  fin_cases u <;> simp [sgn]

lemma norm_sgn (u : ZMod 2) : ‖sgn u‖ = 1 := by
  fin_cases u <;> simp [sgn]

lemma zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

lemma sgn_inj {u v : ZMod 2} (h : sgn u = sgn v) : u = v := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · rfl
  · rw [sgn_zero, sgn_one] at h; norm_num at h
  · rw [sgn_zero, sgn_one] at h; norm_num at h
  · rfl

/-! ### Pauli algebra -/

lemma X_apply (a x y : QBits ι) : pauliX a x y = if x = y + a then 1 else 0 := rfl

lemma X_mul_X (a a' : QBits ι) : pauliX a * pauliX a' = pauliX (a + a') := by
  ext x y
  rw [Matrix.mul_apply, X_apply]
  simp only [X_apply]
  rw [Finset.sum_eq_single (y + a')]
  · simp only [if_true, mul_one]
    congr 1
    apply propext
    constructor <;> intro h <;> rw [h] <;> abel
  · intro z _ hz; simp [hz]
  · simp

lemma Z_eq (b : QBits ι) : pauliZ b = Matrix.diagonal fun x => sgn (∑ i, b i * x i) := rfl

lemma dot_add_right (b x y : QBits ι) :
    ∑ i, b i * (x + y) i = ∑ i, b i * x i + ∑ i, b i * y i := by
  rw [← Finset.sum_add_distrib]; congr 1; ext i; simp [mul_add]

lemma dot_add_left (b b' x : QBits ι) :
    ∑ i, (b + b') i * x i = ∑ i, b i * x i + ∑ i, b' i * x i := by
  rw [← Finset.sum_add_distrib]; congr 1; ext i; simp [add_mul]

lemma Z_mul_Z (b b' : QBits ι) : pauliZ b * pauliZ b' = pauliZ (b + b') := by
  rw [Z_eq, Z_eq, Z_eq, diagonal_mul_diagonal]
  congr 1; ext x; rw [dot_add_left, sgn_add]

lemma Z_mul_X (a b : QBits ι) :
    pauliZ b * pauliX a = sgn (∑ i, b i * a i) • (pauliX a * pauliZ b) := by
  ext x y
  rw [Z_eq, diagonal_mul, Matrix.smul_apply, mul_diagonal, X_apply]
  by_cases h : x = y + a
  · rw [if_pos h, h, dot_add_right, sgn_add]; simp; ring
  · simp [h]

lemma star_X (a : QBits ι) : star (pauliX a) = pauliX a := by
  ext x y
  rw [star_apply, X_apply, X_apply]
  by_cases h : y = x + a
  · rw [if_pos h, if_pos (by rw [h]; ext i; simp; ring_nf; simp [CharTwo.two_eq_zero])]; simp
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [h']; ext i; simp; ring_nf; simp [CharTwo.two_eq_zero])]
    simp

lemma star_Z (b : QBits ι) : star (pauliZ b) = pauliZ b := by
  rw [Z_eq, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext x; exact star_sgn _

lemma X_zero : pauliX (0 : QBits ι) = 1 := by
  ext x y; rw [X_apply, Matrix.one_apply]; simp

lemma Z_zero : pauliZ (0 : QBits ι) = 1 := by
  rw [Z_eq]; simp [sgn_zero]

lemma XZ_unitary (a b : QBits ι) :
    star (pauliX a * pauliZ b) * (pauliX a * pauliZ b) = 1 := by
  rw [star_mul, star_X, star_Z, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliX a),
    X_mul_X]
  have : a + a = 0 := by ext i; simp; ring_nf; simp [CharTwo.two_eq_zero]
  rw [this, X_zero, Matrix.one_mul, Z_mul_Z]
  have : b + b = 0 := by ext i; simp; ring_nf; simp [CharTwo.two_eq_zero]
  rw [this, Z_zero]

lemma XZ_unitary' (a b : QBits ι) :
    (pauliX a * pauliZ b) * star (pauliX a * pauliZ b) = 1 := by
  rw [star_mul, star_X, star_Z, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZ b),
    Z_mul_Z]
  have : b + b = 0 := by ext i; simp; ring_nf; simp [CharTwo.two_eq_zero]
  rw [this, Z_zero, Matrix.one_mul, X_mul_X]
  have : a + a = 0 := by ext i; simp; ring_nf; simp [CharTwo.two_eq_zero]
  rw [this, X_zero]

lemma pauli_mul {P Q : QOp ι} (hP : P ∈ pauliGroup ι) (hQ : Q ∈ pauliGroup ι) :
    P * Q ∈ pauliGroup ι := by
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  obtain ⟨c', hc', a', b', rfl⟩ := hQ
  refine ⟨c * c' * sgn (∑ i, b i * a' i), ?_, a + a', b + b', ?_⟩
  · rw [norm_mul, norm_mul, hc, hc', norm_sgn]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZ b),
      Z_mul_X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliX a), X_mul_X, Z_mul_Z]

lemma pauli_star {P : QOp ι} (hP : P ∈ pauliGroup ι) : star P ∈ pauliGroup ι := by
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  refine ⟨star c * sgn (∑ i, b i * a i), ?_, a, b, ?_⟩
  · rw [norm_mul, norm_star, hc, norm_sgn]; ring
  · rw [star_smul, star_mul, star_X, star_Z, Z_mul_X, smul_smul]

lemma one_pauli : (1 : QOp ι) ∈ pauliGroup ι :=
  ⟨1, by simp, 0, 0, by rw [X_zero, Z_zero, Matrix.mul_one, one_smul]⟩

lemma XZ_pauli (a b : QBits ι) : pauliX a * pauliZ b ∈ pauliGroup ι :=
  ⟨1, by simp, a, b, by rw [one_smul]⟩

lemma pauli_unitary {P : QOp ι} (hP : P ∈ pauliGroup ι) : star P * P = 1 := by
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, XZ_unitary]
  have : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  rw [this, one_smul]

lemma pauli_unitary' {P : QOp ι} (hP : P ∈ pauliGroup ι) : P * star P = 1 := by
  have := pauli_unitary (pauli_star hP)
  rwa [star_star] at this

lemma pauli_mem_unitary {P : QOp ι} (hP : P ∈ pauliGroup ι) :
    P ∈ Matrix.unitaryGroup (QBits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; exact pauli_unitary' hP

lemma cliffordLevel_one : cliffordLevel ι 1 = pauliGroup ι := by
  simp [cliffordLevel]

lemma cliffordLevel_succ_succ (k : ℕ) : cliffordLevel ι (k + 2) =
    {U | U ∈ Matrix.unitaryGroup (QBits ι) ℂ ∧
      ∀ P ∈ pauliGroup ι, U * P * star U ∈ cliffordLevel ι (k + 1)} := by
  simp [cliffordLevel]

/-- Left and right multiplication by Paulis preserves every level `≥ 1`. -/
lemma level_mul (d : ℕ) (hd : 1 ≤ d) : ∀ P ∈ pauliGroup ι, ∀ V : QOp ι,
    (P * V ∈ cliffordLevel ι d ↔ V ∈ cliffordLevel ι d) ∧
      (V * P ∈ cliffordLevel ι d ↔ V ∈ cliffordLevel ι d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro P hP V
    rw [cliffordLevel_one]
    refine ⟨⟨fun h => ?_, fun h => pauli_mul hP h⟩, ⟨fun h => ?_, fun h => pauli_mul h hP⟩⟩
    · have := pauli_mul (pauli_star hP) h
      rwa [← Matrix.mul_assoc, pauli_unitary hP, Matrix.one_mul] at this
    · have := pauli_mul h (pauli_star hP)
      rwa [Matrix.mul_assoc, pauli_unitary' hP, Matrix.mul_one] at this
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    intro P hP V
    rw [cliffordLevel_succ_succ]
    have hPu := pauli_mem_unitary hP
    have hPs := pauli_star hP
    constructor
    · constructor
      · rintro ⟨hu, hc⟩
        refine ⟨?_, fun Q hQ => ?_⟩
        · have := Submonoid.mul_mem _ (pauli_mem_unitary hPs) hu
          rwa [← Matrix.mul_assoc, pauli_unitary hP, Matrix.one_mul] at this
        · have h := hc Q hQ
          rw [star_mul, show P * V * Q * (star V * star P) = P * (V * Q * star V) * star P by
            simp only [Matrix.mul_assoc]] at h
          rwa [(ih (star P) hPs _).2, (ih P hP _).1] at h
      · rintro ⟨hu, hc⟩
        refine ⟨Submonoid.mul_mem _ hPu hu, fun Q hQ => ?_⟩
        rw [star_mul, show P * V * Q * (star V * star P) = P * (V * Q * star V) * star P by
          simp only [Matrix.mul_assoc]]
        rw [(ih (star P) hPs _).2, (ih P hP _).1]
        exact hc Q hQ
    · constructor
      · rintro ⟨hu, hc⟩
        refine ⟨?_, fun Q hQ => ?_⟩
        · have := Submonoid.mul_mem _ hu (pauli_mem_unitary hPs)
          rwa [Matrix.mul_assoc, pauli_unitary' hP, Matrix.mul_one] at this
        · have h := hc (star P * Q * P) (pauli_mul (pauli_mul hPs hQ) hP)
          rw [star_mul] at h
          have e : V * P * (star P * Q * P) * (star P * star V) = V * Q * star V := by
            have h1 : P * star P = 1 := pauli_unitary' hP
            calc V * P * (star P * Q * P) * (star P * star V)
                = V * (P * star P) * Q * (P * star P) * star V := by
                  simp only [Matrix.mul_assoc]
              _ = V * Q * star V := by rw [h1, Matrix.mul_one, Matrix.mul_one]
          rwa [e] at h
      · rintro ⟨hu, hc⟩
        refine ⟨Submonoid.mul_mem _ hu hPu, fun Q hQ => ?_⟩
        rw [star_mul, show V * P * Q * (star P * star V) = V * (P * Q * star P) * star V by
          simp only [Matrix.mul_assoc]]
        exact hc _ (pauli_mul (pauli_mul hP hQ) hPs)

/-! ### Sign gates -/

/-- Discrete derivative. -/
def Dq (a : QBits ι) (g : QBits ι → ZMod 2) : QBits ι → ZMod 2 := fun x => g (x + a) + g x

/-- Algebraic degree `≤ d`, through iterated derivatives. -/
def DegLe : (QBits ι → ZMod 2) → ℕ → Prop
  | g, 0 => ∀ x y, g x = g y
  | g, d + 1 => ∀ a, DegLe (Dq a g) d

lemma signGate_eq (g : QBits ι → ZMod 2) : signGate g = Matrix.diagonal fun x => sgn (g x) := rfl

lemma signGate_unitary (g : QBits ι → ZMod 2) : signGate g ∈ Matrix.unitaryGroup (QBits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, signGate_eq, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; ext x
  simp [star_sgn, sgn_mul_self]

lemma conj_formula (g : QBits ι → ZMod 2) (a b : QBits ι) :
    signGate g * (pauliX a * pauliZ b) * star (signGate g) =
      pauliX a * pauliZ b * signGate (Dq a g) := by
  rw [signGate_eq, signGate_eq, star_eq_conjTranspose, diagonal_conjTranspose, Z_eq]
  ext x y
  simp only [mul_diagonal, diagonal_mul, X_apply, Pi.star_apply, star_sgn]
  by_cases h : x = y + a
  · simp only [if_pos h, Dq, h, sgn_add]; ring
  · simp [h]

lemma level0 (g : QBits ι → ZMod 2) : signGate g ∈ cliffordLevel ι 0 ↔ DegLe g 0 := by
  show signGate g ∈ scalarOps ι ↔ ∀ x y, g x = g y
  constructor
  · rintro ⟨c, _, hc⟩ x y
    have hx := congrFun (congrFun hc x) x
    have hy := congrFun (congrFun hc y) y
    rw [signGate_eq, diagonal_apply_eq] at hx hy
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hx hy
    exact sgn_inj (hx.trans hy.symm)
  · intro h
    refine ⟨sgn (g 0), norm_sgn _, ?_⟩
    rw [signGate_eq]
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [h x 0]
    · simp [hxy, Matrix.one_apply_ne hxy]

/-- Additive functions on bit strings are linear. -/
lemma additive_linear (h : QBits ι → ZMod 2) (hadd : ∀ x y, h (x + y) = h x + h y) (x : QBits ι) :
    h x = ∑ i, h (Pi.single i 1) * x i := by
  let H : QBits ι →+ ZMod 2 := AddMonoidHom.mk' h hadd
  have hx : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  have : h x = H x := rfl
  rw [this, hx, map_sum]
  congr 1; ext i
  show h (Pi.single i (x i)) = h (Pi.single i 1) * (∑ j, Pi.single j (x j)) i
  rw [Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hz : h 0 = 0 := by have := hadd 0 0; simp at this; exact this
  generalize x i = t
  rcases zmod2_cases t with rfl | rfl
  · rw [Pi.single_zero, hz, mul_zero]
  · rw [mul_one]

lemma level1 (g : QBits ι → ZMod 2) : signGate g ∈ cliffordLevel ι 1 ↔ DegLe g 1 := by
  rw [cliffordLevel_one]
  show signGate g ∈ pauliGroup ι ↔ ∀ a, ∀ x y, Dq a g x = Dq a g y
  constructor
  · rintro ⟨c, _, a, b, hc⟩
    have ha : a = 0 := by
      by_contra hne
      have h0 := congrFun (congrFun hc 0) 0
      rw [signGate_eq, diagonal_apply_eq, Matrix.smul_apply, Z_eq, mul_diagonal, X_apply] at h0
      have : ¬ ((0 : QBits ι) = 0 + a) := by intro h; apply hne; rw [h]; simp
      rw [if_neg this] at h0
      simp at h0
      exact sgn_ne_zero _ h0
    subst ha
    rw [X_zero, Matrix.one_mul] at hc
    have hx : ∀ x, sgn (g x) = c * sgn (∑ i, b i * x i) := by
      intro x
      have := congrFun (congrFun hc x) x
      rw [signGate_eq, diagonal_apply_eq, Matrix.smul_apply, Z_eq, diagonal_apply_eq] at this
      simpa using this
    intro a x y
    apply sgn_inj
    simp only [Dq, sgn_add, hx, dot_add_right]
    have e1 := sgn_mul_self (∑ i, b i * x i)
    have e2 := sgn_mul_self (∑ i, b i * y i)
    linear_combination (c * c * sgn (∑ i, b i * a i)) * e1 - (c * c * sgn (∑ i, b i * a i)) * e2
  · intro hD
    set h : QBits ι → ZMod 2 := fun x => g x + g 0 with hh
    have hadd : ∀ x y, h (x + y) = h x + h y := by
      intro x y
      have := hD y x 0
      simp only [Dq, zero_add] at this
      simp only [hh]
      revert this
      generalize g (x + y) = A
      generalize g x = B
      generalize g y = C
      generalize g 0 = E
      revert A B C E
      decide
    refine ⟨sgn (g 0), norm_sgn _, 0, fun i => h (Pi.single i 1), ?_⟩
    rw [X_zero, Matrix.one_mul, signGate_eq, Z_eq]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have : g x = h x + g 0 := by
        show g x = g x + g 0 + g 0
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [this, sgn_add, additive_linear h hadd x]; ring
    · simp [hxy]

lemma levelA (d : ℕ) (hd : 1 ≤ d) : ∀ g : QBits ι → ZMod 2,
    signGate g ∈ cliffordLevel ι d ↔ DegLe g d := by
  induction d, hd using Nat.le_induction with
  | base => exact level1
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    intro g
    rw [cliffordLevel_succ_succ]
    show _ ↔ ∀ a, DegLe (Dq a g) (j + 1)
    constructor
    · rintro ⟨_, hc⟩ a
      have h := hc _ (XZ_pauli a 0)
      rw [conj_formula, (level_mul (j + 1) (by omega) _ (XZ_pauli a 0) _).1] at h
      exact (ih _).1 h
    · intro hD
      refine ⟨signGate_unitary g, fun P hP => ?_⟩
      obtain ⟨c, hc, a, b, rfl⟩ := hP
      rw [Matrix.mul_smul, Matrix.smul_mul, conj_formula, ← Matrix.smul_mul,
        (level_mul (j + 1) (by omega) _ ⟨c, hc, a, b, rfl⟩ _).1]
      exact (ih _).2 (hD a)

/-! ### Part B: degrees of functions on `F = 𝔽_{2^s}` -/

section PartB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- `F₂`-valued degree on `F`. -/
def DegF : (F → ZMod 2) → ℕ → Prop
  | φ, 0 => ∀ x y, φ x = φ y
  | φ, d + 1 => ∀ α, DegF (fun γ => φ (γ + α) + φ γ) d

/-- `F`-valued degree on `F`. -/
def DegV : (F → F) → ℕ → Prop
  | Ψ, 0 => ∀ x y, Ψ x = Ψ y
  | Ψ, d + 1 => ∀ α, DegV (fun γ => Ψ (γ + α) - Ψ γ) d

lemma transfer {s : ℕ} (L : (Fin s → ZMod 2) → F) (hL : ∀ x y, L (x + y) = L x + L y)
    (hLs : Function.Surjective L) :
    ∀ (d : ℕ) (φ : F → ZMod 2), DegLe (fun b => φ (L b)) d ↔ DegF φ d := by
  intro d
  induction d with
  | zero =>
    intro φ
    show (∀ x y, φ (L x) = φ (L y)) ↔ ∀ x y, φ x = φ y
    constructor
    · intro h x y
      obtain ⟨x', rfl⟩ := hLs x; obtain ⟨y', rfl⟩ := hLs y; exact h x' y'
    · intro h x y; exact h _ _
  | succ d ih =>
    intro φ
    show (∀ a, DegLe (Dq a fun b => φ (L b)) d) ↔ ∀ α, DegF (fun γ => φ (γ + α) + φ γ) d
    have e : ∀ a, (Dq a fun b => φ (L b)) = fun b => (fun γ => φ (γ + L a) + φ γ) (L b) := by
      intro a; funext b; simp only [Dq, hL]
    constructor
    · intro h α
      obtain ⟨a, rfl⟩ := hLs α
      have := h a; rw [e] at this; exact (ih (fun γ => φ (γ + L a) + φ γ)).1 this
    · intro h a
      rw [e]; exact (ih (fun γ => φ (γ + L a) + φ γ)).2 (h _)

lemma toBit_zero : toBit (0 : F) = 0 := by simp [toBit]
lemma toBit_one : toBit (1 : F) = 1 := by simp [toBit]

lemma F_two : (2 : F) = 0 := CharTwo.two_eq_zero

lemma sub01 {u v : F} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) : u - v = 0 ∨ u - v = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · left; ring
  · right; rw [zero_sub, CharTwo.neg_eq]
  · right; ring
  · left; ring

lemma toBit_sub {u v : F} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    toBit (u - v) = toBit u + toBit v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [toBit_zero]
  · rw [zero_sub, CharTwo.neg_eq, toBit_zero, toBit_one, zero_add]
  · rw [sub_zero, toBit_zero, add_zero]
  · rw [sub_self, toBit_zero, toBit_one, CharTwo.add_self_eq_zero]

lemma toBit_transfer : ∀ (d : ℕ) (Ψ : F → F), (∀ γ, Ψ γ = 0 ∨ Ψ γ = 1) →
    (DegF (fun γ => toBit (Ψ γ)) d ↔ DegV Ψ d) := by
  intro d
  induction d with
  | zero =>
    intro Ψ hΨ
    show (∀ x y, toBit (Ψ x) = toBit (Ψ y)) ↔ ∀ x y, Ψ x = Ψ y
    constructor
    · intro h x y
      have := h x y
      rcases hΨ x with hx | hx <;> rcases hΨ y with hy | hy <;> rw [hx, hy] at this ⊢ <;>
        simp [toBit_zero, toBit_one] at this ⊢
    · intro h x y; rw [h x y]
  | succ d ih =>
    intro Ψ hΨ
    show (∀ α, DegF (fun γ => toBit (Ψ (γ + α)) + toBit (Ψ γ)) d) ↔
      ∀ α, DegV (fun γ => Ψ (γ + α) - Ψ γ) d
    have e : ∀ α, (fun γ => toBit (Ψ (γ + α)) + toBit (Ψ γ)) =
        fun γ => toBit ((fun γ => Ψ (γ + α) - Ψ γ) γ) := by
      intro α; funext γ; rw [toBit_sub (hΨ _) (hΨ _)]
    have h01 : ∀ α γ, (fun γ => Ψ (γ + α) - Ψ γ) γ = 0 ∨ (fun γ => Ψ (γ + α) - Ψ γ) γ = 1 :=
      fun α γ => sub01 (hΨ _) (hΨ _)
    constructor
    · intro h α; have := h α; rw [e, ih _ (h01 α)] at this; exact this
    · intro h α; rw [e, ih _ (h01 α)]; exact h α

lemma DegV_congr {Ψ Φ : F → F} (h : ∀ γ, Ψ γ = Φ γ) (d : ℕ) : DegV Ψ d ↔ DegV Φ d := by
  have : Ψ = Φ := funext h
  rw [this]

lemma DegV_const : ∀ (d : ℕ) (c : F), DegV (fun _ : F => c) d := by
  intro d
  induction d with
  | zero => intro c x y; rfl
  | succ d ih =>
    intro c α
    have : (fun γ : F => (fun _ : F => c) (γ + α) - (fun _ : F => c) γ) = fun _ => (0 : F) := by
      funext γ; simp
    rw [this]; exact ih 0

lemma DegV_mono : ∀ (d : ℕ) (Ψ : F → F), DegV Ψ d → DegV Ψ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro Ψ h α
    have : (fun γ => Ψ (γ + α) - Ψ γ) = fun _ => (0 : F) := by
      funext γ; rw [h (γ + α) γ, sub_self]
    rw [this]; exact DegV_const 0 0
  | succ d ih =>
    intro Ψ h α
    exact ih _ (h α)

lemma DegV_mono' (Ψ : F → F) {d e : ℕ} (hde : d ≤ e) (h : DegV Ψ d) : DegV Ψ e := by
  induction e, hde using Nat.le_induction with
  | base => exact h
  | succ e _ ih => exact DegV_mono e Ψ ih

lemma DegV_add : ∀ (d : ℕ) (Ψ Φ : F → F), DegV Ψ d → DegV Φ d → DegV (fun γ => Ψ γ + Φ γ) d := by
  intro d
  induction d with
  | zero => intro Ψ Φ h1 h2 x y; show Ψ x + Φ x = Ψ y + Φ y; rw [h1 x y, h2 x y]
  | succ d ih =>
    intro Ψ Φ h1 h2 α
    have : (fun γ => (fun γ => Ψ γ + Φ γ) (γ + α) - (fun γ => Ψ γ + Φ γ) γ) =
        fun γ => (fun γ => Ψ (γ + α) - Ψ γ) γ + (fun γ => Φ (γ + α) - Φ γ) γ := by
      funext γ; ring
    rw [this]; exact ih _ _ (h1 α) (h2 α)

lemma DegV_sum {κ : Type*} (S : Finset κ) (Ψ : κ → F → F) (d : ℕ) (h : ∀ k ∈ S, DegV (Ψ k) d) :
    DegV (fun γ => ∑ k ∈ S, Ψ k γ) d := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using DegV_const d 0
  | insert k S hk ih =>
    have e : (fun γ => ∑ k' ∈ insert k S, Ψ k' γ) = fun γ => Ψ k γ + ∑ k' ∈ S, Ψ k' γ := by
      funext γ; rw [Finset.sum_insert hk]
    rw [e]
    exact DegV_add d _ _ (h k (Finset.mem_insert_self _ _))
      (ih (fun k' hk' => h k' (Finset.mem_insert_of_mem hk')))

/-- composition with an additive map -/
lemma DegV_addHom (A : F →+ F) : ∀ (d : ℕ) (Ψ : F → F), DegV Ψ d → DegV (fun γ => A (Ψ γ)) d := by
  intro d
  induction d with
  | zero => intro Ψ h x y; show A (Ψ x) = A (Ψ y); rw [h x y]
  | succ d ih =>
    intro Ψ h α
    have : (fun γ => (fun γ => A (Ψ γ)) (γ + α) - (fun γ => A (Ψ γ)) γ) =
        fun γ => A ((fun γ => Ψ (γ + α) - Ψ γ) γ) := by
      funext γ; simp [map_sub]
    rw [this]; exact ih _ (h α)

lemma DegV_smul (c : F) (d : ℕ) (Ψ : F → F) (h : DegV Ψ d) : DegV (fun γ => c * Ψ γ) d :=
  DegV_addHom (AddMonoidHom.mulLeft c) d Ψ h

lemma DegV_shift : ∀ (d : ℕ) (Ψ : F → F) (β : F), DegV Ψ d → DegV (fun γ => Ψ (γ + β)) d := by
  intro d
  induction d with
  | zero => intro Ψ β h x y; exact h _ _
  | succ d ih =>
    intro Ψ β h α
    have : (fun γ => (fun γ => Ψ (γ + β)) (γ + α) - (fun γ => Ψ (γ + β)) γ) =
        fun γ => (fun γ => Ψ (γ + α) - Ψ γ) (γ + β) := by
      funext γ; simp only; rw [add_right_comm]
    rw [this]; exact ih _ β (h α)

lemma DegV_mul : ∀ (N : ℕ) (d₁ d₂ : ℕ), d₁ + d₂ = N → ∀ (Ψ Φ : F → F), DegV Ψ d₁ → DegV Φ d₂ →
    DegV (fun γ => Ψ γ * Φ γ) N := by
  intro N
  induction N with
  | zero =>
    intro d₁ d₂ h Ψ Φ h1 h2
    have e1 : d₁ = 0 := by omega
    have e2 : d₂ = 0 := by omega
    subst e1 e2
    intro x y; show Ψ x * Φ x = Ψ y * Φ y; rw [h1 x y, h2 x y]
  | succ N ih =>
    intro d₁ d₂ h Ψ Φ h1 h2 α
    have e : (fun γ => (fun γ => Ψ γ * Φ γ) (γ + α) - (fun γ => Ψ γ * Φ γ) γ) =
        fun γ => (fun γ => Ψ (γ + α) - Ψ γ) γ * (fun γ => Φ (γ + α)) γ +
          (fun γ => Ψ γ * (Φ (γ + α) - Φ γ)) γ := by
      funext γ; ring
    rw [e]
    apply DegV_add
    · -- first term
      rcases Nat.eq_zero_or_pos d₁ with hd | hd
      · subst hd
        have : (fun γ => Ψ (γ + α) - Ψ γ) = fun _ => (0 : F) := by
          funext γ; rw [h1 (γ + α) γ, sub_self]
        have e' : (fun γ => (fun γ => Ψ (γ + α) - Ψ γ) γ * (fun γ => Φ (γ + α)) γ) =
            fun _ => (0 : F) := by
          funext γ; simp only; rw [h1 (γ + α) γ, sub_self, zero_mul]
        rw [e']; exact DegV_const _ 0
      · obtain ⟨d₁', rfl⟩ : ∃ d₁', d₁ = d₁' + 1 := ⟨d₁ - 1, by omega⟩
        exact ih d₁' d₂ (by omega) _ _ (h1 α) (DegV_shift _ _ _ h2)
    · rcases Nat.eq_zero_or_pos d₂ with hd | hd
      · subst hd
        have e' : (fun γ => Ψ γ * (Φ (γ + α) - Φ γ)) = fun _ => (0 : F) := by
          funext γ; rw [h2 (γ + α) γ, sub_self, mul_zero]
        rw [e']; exact DegV_const _ 0
      · obtain ⟨d₂', rfl⟩ : ∃ d₂', d₂ = d₂' + 1 := ⟨d₂ - 1, by omega⟩
        exact ih d₁ d₂' (by omega) _ _ h1 (h2 α)

lemma binWt_zero : binWt 0 = 0 := by simp [binWt]

lemma binWt_eq (k : ℕ) (hk : 0 < k) : binWt k = k % 2 + binWt (k / 2) := by
  unfold binWt
  rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]

lemma binWt_double (k : ℕ) : binWt (2 * k) = binWt k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [binWt_eq (2 * k) (by omega)]
    rw [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, zero_add]

lemma binWt_double_add_one (k : ℕ) : binWt (2 * k + 1) = binWt k + 1 := by
  rw [binWt_eq (2 * k + 1) (by omega)]
  rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; ring

lemma binWt_two_pow_mul (t k : ℕ) : binWt (2 ^ t * k) = binWt k := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, mul_comm (2 ^ t) 2, mul_assoc, binWt_double, ih]

lemma frob_add (j : ℕ) (x y : F) : (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) :=
  add_pow_char_pow x y 2 j

/-- the Frobenius power as an additive map -/
def frobHom (j : ℕ) : F →+ F where
  toFun x := x ^ (2 ^ j)
  map_zero' := by simp
  map_add' x y := frob_add j x y

lemma DegV_pow : ∀ k : ℕ, DegV (fun γ : F => γ ^ k) (binWt k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [binWt_zero] using DegV_const 0 (1 : F)
    · have hm : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      have hsq : DegV (fun γ : F => (γ ^ (k / 2)) ^ 2) (binWt (k / 2)) := by
        have := DegV_addHom (frobHom 1) _ _ (ih _ hm)
        simpa [frobHom] using this
      rcases Nat.mod_two_eq_zero_or_one k with hr | hr
      · have e : (fun γ : F => γ ^ k) = fun γ => (γ ^ (k / 2)) ^ 2 := by
          funext γ; rw [← pow_mul]; congr 1; omega
        rw [e, binWt_eq k hk, hr, zero_add]; exact hsq
      · have e : (fun γ : F => γ ^ k) = fun γ => (γ ^ (k / 2)) ^ 2 * γ := by
          funext γ; rw [← pow_mul, ← pow_succ]; congr 1; omega
        have hid : DegV (fun γ : F => γ) 1 := by
          intro α
          have : (fun γ : F => (fun γ : F => γ) (γ + α) - (fun γ : F => γ) γ) = fun _ => α := by
            funext γ; ring
          rw [this]; exact DegV_const 0 α
        rw [e, binWt_eq k hk, hr, add_comm]
        exact DegV_mul _ _ _ rfl _ _ hsq hid

/-- polynomial functions of degree `< |F|` are determined by their values -/
lemma PU (q : ℕ) (hq : Fintype.card F = q) (S : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g S)
    (hgq : ∀ k ∈ S, g k < q) (c : ℕ → F) (h : ∀ α : F, ∑ k ∈ S, c k * α ^ (g k) = 0) :
    ∀ k ∈ S, c k = 0 := by
  classical
  set p : Polynomial F := ∑ k ∈ S, Polynomial.C (c k) * Polynomial.X ^ (g k) with hp
  have hq1 : 1 ≤ q := by rw [← hq]; exact Fintype.card_pos
  have hdeg : p.natDegree < q := by
    have : p.natDegree ≤ q - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hgq k hk; omega)
    omega
  have hev : ∀ α : F, p.eval α = 0 := by
    intro α; rw [hp, Polynomial.eval_finset_sum]; simpa using h α
  have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := id) Function.injective_id (fun α => hev α) (by rw [hq]; exact hdeg)
  intro k hk
  have hc := congrArg (fun r => Polynomial.coeff r (g k)) hp0
  simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa using hc
  · intro k' hk' hne
    rw [if_neg]; intro h'; exact hne (hg hk' hk h'.symm)
  · intro h'; exact absurd hk h'

/-- univariate polynomial functions -/
def Fa (q : ℕ) (a : ℕ → F) (γ : F) : F := ∑ k ∈ Finset.range q, a k * γ ^ k

/-- coefficients of a derivative -/
def bco (q : ℕ) (a : ℕ → F) (α : F) (j : ℕ) : F :=
  ∑ k ∈ Finset.range q, if j < k then a k * (Nat.choose k j : F) * α ^ (k - j) else 0

lemma D_Fa (q : ℕ) (a : ℕ → F) (α γ : F) :
    Fa q a (γ + α) - Fa q a γ = Fa q (bco q a α) γ := by
  unfold Fa bco
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, mul_one, mul_add, add_sub_cancel_right, Finset.mul_sum]
  have : (Finset.range q).filter (fun j => j < k) = Finset.range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun j => j < k), this]
  rw [Finset.sum_eq_zero (s := (Finset.range q).filter (fun j => ¬ j < k))
    (fun j hj => by rw [Finset.mem_filter] at hj; rw [if_neg hj.2, zero_mul])]
  rw [add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_pos hj]; ring

lemma odd_cast_eq_one (m : ℕ) (hm : Odd m) : (m : F) = 1 := by
  obtain ⟨r, rfl⟩ := hm
  push_cast; rw [F_two, zero_mul, zero_add]

lemma choose_odd (t m : ℕ) (hm : Odd m) : Odd (Nat.choose (2 ^ t * m) (2 ^ t)) := by
  induction t with
  | zero => simpa using hm
  | succ t ih =>
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 ^ (t + 1) * m)
      (k := 2 ^ (t + 1)) (p := 2)
    have e1 : 2 ^ (t + 1) * m % 2 = 0 := by rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
    have e2 : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; simp
    have e3 : 2 ^ (t + 1) * m / 2 = 2 ^ t * m := by
      rw [pow_succ, mul_comm (2 ^ t) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have e4 : 2 ^ (t + 1) / 2 = 2 ^ t := by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [e1, e2, e3, e4, Nat.choose_self, one_mul] at h
    rw [Nat.odd_iff] at ih ⊢
    rw [h]; exact ih

lemma KL (q : ℕ) (hq : Fintype.card F = q) :
    ∀ (e : ℕ) (a : ℕ → F), DegV (Fa q a) e → ∀ k < q, e < binWt k → a k = 0 := by
  have hq1 : 1 ≤ q := by rw [← hq]; exact Fintype.card_pos
  intro e
  induction e with
  | zero =>
    intro a h k hk hw
    have hk0 : k ≠ 0 := by rintro rfl; rw [binWt_zero] at hw; omega
    have h0 : Fa q a 0 = a 0 := by
      unfold Fa
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; rw [zero_pow hb, mul_zero]
      · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
    have key : ∀ α : F, ∑ k ∈ (Finset.range q).erase 0, a k * α ^ (id k) = 0 := by
      intro α
      have := h α 0
      rw [h0] at this
      unfold Fa at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < q))] at this
      simp only [pow_zero, mul_one] at this
      simp only [id]
      linear_combination this
    exact PU q hq _ id (fun _ _ _ _ h => h) (fun k hk => by
      simp only [id]; exact Finset.mem_range.mp (Finset.mem_of_mem_erase hk)) a key k
      (Finset.mem_erase.mpr ⟨hk0, Finset.mem_range.mpr hk⟩)
  | succ e ih =>
    intro a h k hk hw
    have hD : ∀ α : F, ∀ j < q, e < binWt j → bco q a α j = 0 := by
      intro α
      have h1 := h α
      rw [DegV_congr (fun γ => D_Fa q a α γ)] at h1
      exact ih _ h1
    have hk0 : k ≠ 0 := by rintro rfl; rw [binWt_zero] at hw; omega
    obtain ⟨t, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk0
    obtain ⟨m', rfl⟩ := hm
    set j := 2 ^ (t + 1) * m' with hj
    have hjk : j < 2 ^ t * (2 * m' + 1) := by
      rw [hj, pow_succ]; have := Nat.one_le_two_pow (n := t); nlinarith
    have hwj : binWt j = binWt m' := by rw [hj, binWt_two_pow_mul]
    have hwk : binWt (2 ^ t * (2 * m' + 1)) = binWt m' + 1 := by
      rw [binWt_two_pow_mul, binWt_double_add_one]
    have hjq : j < q := by omega
    have hbj : ∀ α : F, bco q a α j = 0 := fun α => hD α j hjq (by omega)
    have key : ∀ α : F, ∑ k' ∈ (Finset.range q).filter (fun k' => j < k'),
        (a k' * (Nat.choose k' j : F)) * α ^ (k' - j) = 0 := by
      intro α
      have := hbj α
      unfold bco at this
      rw [Finset.sum_filter]
      refine Eq.trans ?_ this
      apply Finset.sum_congr rfl
      intro k' _
      split_ifs <;> ring
    have hmem : 2 ^ t * (2 * m' + 1) ∈ (Finset.range q).filter (fun k' => j < k') := by
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hk, hjk⟩
    have hzero := PU q hq _ (fun k' => k' - j) (by
      intro x hx y hy hxy
      have hx' : x ∈ (Finset.range q).filter (fun k' => j < k') := hx
      have hy' : y ∈ (Finset.range q).filter (fun k' => j < k') := hy
      rw [Finset.mem_filter] at hx' hy'
      have hxy' : x - j = y - j := hxy
      omega) (by
      intro k' hk'
      rw [Finset.mem_filter, Finset.mem_range] at hk'
      show k' - j < q
      omega) _ key _ hmem
    have hch : Odd (Nat.choose (2 ^ t * (2 * m' + 1)) j) := by
      have e : j = 2 ^ t * (2 * m' + 1) - 2 ^ t := by
        rw [hj, pow_succ]; rw [Nat.mul_add, mul_one]; ring_nf; omega
      rw [e, Nat.choose_symm (by nlinarith [Nat.one_le_two_pow (n := t)])]
      exact choose_odd t _ ⟨m', rfl⟩
    rw [odd_cast_eq_one _ hch, mul_one] at hzero
    exact hzero

end PartB

/-! ### The field `F_{2^s}` -/

section Final

variable (s : ℕ)

lemma card_F (hs : 1 ≤ s) : Fintype.card (BinField s) = 2 ^ s := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s (by omega)

lemma pow_mod_ne (hs : 1 ≤ s) (γ : BinField s) (hγ : γ ≠ 0) (N : ℕ) :
    γ ^ N = γ ^ (N % (2 ^ s - 1)) := by
  have h1 : γ ^ (2 ^ s - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one γ hγ
    rwa [card_F s hs] at this
  conv_lhs => rw [← Nat.div_add_mod N (2 ^ s - 1), pow_add, pow_mul, h1, one_pow, one_mul]

lemma odd_q (hs : 1 ≤ s) : Odd (2 ^ s - 1) := by
  have he : Even (2 ^ s) := (Nat.even_pow' (by omega)).mpr even_two
  exact Nat.Even.sub_odd (Nat.one_le_two_pow) he odd_one

lemma not_dvd_q (hs : 1 ≤ s) (n j : ℕ) (hn1 : 1 ≤ n) (hn : n < 2 ^ s - 1) :
    ¬ (2 ^ s - 1) ∣ n * 2 ^ j := by
  intro h
  have hc : Nat.Coprime (2 ^ s - 1) (2 ^ j) :=
    Nat.Coprime.pow_right j ((odd_q s hs).coprime_two_right)
  have := hc.dvd_of_dvd_mul_right h
  have := Nat.eq_zero_of_dvd_of_lt this hn
  omega

lemma pow_reduce (hs : 1 ≤ s) (γ : BinField s) (n j : ℕ) (hn1 : 1 ≤ n) (hn : n < 2 ^ s - 1) :
    γ ^ (n * 2 ^ j) = γ ^ (n * 2 ^ j % (2 ^ s - 1)) := by
  by_cases hγ : γ = 0
  · subst hγ
    have h1 : n * 2 ^ j ≠ 0 := by positivity
    have h2 : n * 2 ^ j % (2 ^ s - 1) ≠ 0 := by
      intro h; exact not_dvd_q s hs n j hn1 hn (Nat.dvd_of_mod_eq_zero h)
    rw [zero_pow h1, zero_pow h2]
  · exact pow_mod_ne s hs γ hγ _

def cosetSet (n : ℕ) : Set ℕ := {j : ℕ | 1 ≤ j ∧ 2 ^ j * n % (2 ^ s - 1) = n % (2 ^ s - 1)}

lemma s_mem_coset (hs : 1 ≤ s) (n : ℕ) : s ∈ cosetSet s n := by
  refine ⟨hs, ?_⟩
  have : 2 ^ s * n = n + (2 ^ s - 1) * n := by
    have := Nat.one_le_two_pow (n := s)
    zify [this]; ring
  rw [this, Nat.add_mul_mod_self_left]

lemma coset_mem (hs : 1 ≤ s) (n : ℕ) : cosetSize s n ∈ cosetSet s n :=
  Nat.sInf_mem ⟨s, s_mem_coset s hs n⟩

lemma coset_min (n j : ℕ) (hj1 : 1 ≤ j) (hj : j < cosetSize s n) :
    2 ^ j * n % (2 ^ s - 1) ≠ n % (2 ^ s - 1) := by
  intro h
  exact Nat.notMem_of_lt_sInf hj ⟨hj1, h⟩

lemma trL_sq (ℓ : ℕ) (x : BinField s) (hx : x ^ (2 ^ ℓ) = x) :
    trL ℓ x * trL ℓ x = trL ℓ x := by
  unfold trL
  have h2 : (∑ j ∈ Finset.range ℓ, x ^ 2 ^ j) * (∑ j ∈ Finset.range ℓ, x ^ 2 ^ j) =
      ∑ j ∈ Finset.range ℓ, x ^ 2 ^ (j + 1) := by
    rw [← sq]
    have := map_sum (frobHom (F := BinField s) 1) (fun j => x ^ 2 ^ j) (Finset.range ℓ)
    simp only [frobHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_one] at this
    rw [this]
    apply Finset.sum_congr rfl; intro j _; rw [← pow_mul, pow_succ]
  rw [h2]
  have e1 := Finset.sum_range_succ (fun j => x ^ 2 ^ j) ℓ
  have e2 := Finset.sum_range_succ' (fun j => x ^ 2 ^ j) ℓ
  simp only [pow_zero, pow_one] at e2
  rw [hx] at e1
  have : ∑ j ∈ Finset.range ℓ, x ^ 2 ^ (j + 1) = ∑ j ∈ Finset.range ℓ, x ^ 2 ^ j := by
    have := e1.symm.trans e2
    linear_combination -this
  exact this

lemma trL_01 (ℓ : ℕ) (x : BinField s) (hx : x ^ (2 ^ ℓ) = x) :
    trL ℓ x = 0 ∨ trL ℓ x = 1 := by
  have h := trL_sq s ℓ x hx
  have : trL ℓ x * (trL ℓ x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · left; exact h0
  · right; linear_combination h1

lemma frob_fix (hs : 1 ≤ s) (n : ℕ) (hn : n < 2 ^ s - 1) (c : BinField s)
    (hc : c ^ (2 ^ cosetSize s n) = c) (γ : BinField s) :
    (c * γ ^ n) ^ (2 ^ cosetSize s n) = c * γ ^ n := by
  rw [mul_pow, hc, ← pow_mul]
  congr 1
  have hmem := coset_mem s hs n
  by_cases hγ : γ = 0
  · subst hγ
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [zero_pow (by positivity), zero_pow (by omega)]
  · rw [pow_mod_ne s hs γ hγ (n * _), mul_comm n, hmem.2, ← pow_mod_ne s hs γ hγ]

/-- coefficient vector of `trL ℓ (c γ^n)` -/
def coefT (n ℓ : ℕ) (c : BinField s) (k : ℕ) : BinField s :=
  ∑ j ∈ Finset.range ℓ, if k = n * 2 ^ j % (2 ^ s - 1) then c ^ (2 ^ j) else 0

lemma repr_T (hs : 1 ≤ s) (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 2 ^ s - 1) (c : BinField s) (γ : BinField s) :
    trL (cosetSize s n) (c * γ ^ n) = Fa (2 ^ s) (coefT s n (cosetSize s n) c) γ := by
  unfold trL Fa coefT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← pow_mul, pow_reduce s hs γ n j hn1 hn]
  rw [Finset.sum_eq_single (n * 2 ^ j % (2 ^ s - 1))]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg hb, zero_mul]
  · intro h; exfalso; apply h; rw [Finset.mem_range]
    have := Nat.mod_lt (n * 2 ^ j) (show 2 ^ s - 1 > 0 by omega)
    omega

lemma coefT_n (hs : 1 ≤ s) (n : ℕ) (hn : n < 2 ^ s - 1) (c : BinField s) :
    coefT s n (cosetSize s n) c n = c := by
  unfold coefT
  have hℓ := (coset_mem s hs n).1
  rw [Finset.sum_eq_single 0]
  · rw [if_pos (by rw [pow_zero, mul_one, Nat.mod_eq_of_lt hn]), pow_zero, pow_one]
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    rw [if_neg]
    intro h
    apply coset_min s n j (by omega) hj
    rw [mul_comm, ← h, Nat.mod_eq_of_lt hn]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end Final


section T39

variable (s : ℕ)

lemma frob_fix' (hs : 1 ≤ s) (n : ℕ) (c : BinField s)
    (hc : c ^ (2 ^ cosetSize s n) = c) (γ : BinField s) :
    (c * γ ^ n) ^ (2 ^ cosetSize s n) = c * γ ^ n := by
  rw [mul_pow, hc, ← pow_mul]
  congr 1
  have hmem := coset_mem s hs n
  by_cases hγ : γ = 0
  · subst hγ
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [zero_pow (by positivity), zero_pow (by omega)]
  · rw [pow_mod_ne s hs γ hγ (n * _), mul_comm n, hmem.2, ← pow_mod_ne s hs γ hγ]

lemma add01 {u v : BinField s} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    u + v = 0 ∨ u + v = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · left; ring
  · right; ring
  · right; ring
  · left; exact CharTwo.add_self_eq_zero 1

lemma sum01 {κ : Type*} (S : Finset κ) (f : κ → BinField s) (hf : ∀ i ∈ S, f i = 0 ∨ f i = 1) :
    ∑ i ∈ S, f i = 0 ∨ ∑ i ∈ S, f i = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact add01 s (hf k (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma algebraMap01 (c₀ : ZMod 2) :
    algebraMap (ZMod 2) (BinField s) c₀ = 0 ∨ algebraMap (ZMod 2) (BinField s) c₀ = 1 := by
  rcases zmod2_cases c₀ with rfl | rfl
  · left; simp
  · right; simp

lemma coset_le (hs : 1 ≤ s) (n : ℕ) : cosetSize s n ≤ s := Nat.sInf_le (s_mem_coset s hs n)

lemma cosetSize_top (hs : 1 ≤ s) : cosetSize s (2 ^ s - 1) = 1 := by
  have h1 : 1 ∈ cosetSet s (2 ^ s - 1) := ⟨le_refl 1, by simp [Nat.mul_mod_left]⟩
  have hle : cosetSize s (2 ^ s - 1) ≤ 1 := Nat.sInf_le h1
  have hge := (coset_mem s hs (2 ^ s - 1)).1
  omega

/-- two smallest coset representatives in the same coset coincide -/
lemma rep_unique (hs : 1 ≤ s) (i i' j : ℕ) (hi : IsCosetRep s i) (hi' : IsCosetRep s i')
    (hilt : i < 2 ^ s - 1) (hi'lt : i' < 2 ^ s - 1) (hj : j < cosetSize s i')
    (h : i = i' * 2 ^ j % (2 ^ s - 1)) : i = i' := by
  have hjs : j < s := lt_of_lt_of_le hj (coset_le s hs i')
  have h1 : i' ≤ i := by
    have := hi' j hjs
    rw [h, mul_comm]; exact this
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h, pow_zero, mul_one, Nat.mod_eq_of_lt hi'lt]
  · have hj' : s - j < s := by omega
    have h2 : 2 ^ (s - j) * i % (2 ^ s - 1) = i' := by
      have hm : (2 ^ s - 1) ∣ 2 ^ s - 1 := dvd_refl _
      have e1 : i ≡ i' * 2 ^ j [MOD 2 ^ s - 1] := by rw [h]; exact Nat.mod_modEq _ _
      have e2 : 2 ^ (s - j) * i ≡ 2 ^ (s - j) * (i' * 2 ^ j) [MOD 2 ^ s - 1] := e1.mul_left _
      have e3 : 2 ^ (s - j) * (i' * 2 ^ j) = i' * 2 ^ s := by
        rw [mul_comm i', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjs.le, mul_comm]
      have e4 : i' * 2 ^ s ≡ i' * 1 [MOD 2 ^ s - 1] :=
        Nat.ModEq.mul_left _ ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl).symm
      rw [e3] at e2
      have := e2.trans e4
      rw [mul_one] at this
      rw [this, Nat.mod_eq_of_lt hi'lt]
    have := hi (s - j) hj'
    omega

/-- the coefficient vector of `f` -/
def coef39 (c₀ : ZMod 2) (c : ℕ → BinField s) (k : ℕ) : BinField s :=
  (if k = 0 then algebraMap (ZMod 2) (BinField s) c₀ else 0) +
    ∑ i ∈ (Finset.Ico 1 (2 ^ s - 1)).filter (IsCosetRep s), coefT s i (cosetSize s i) (c i) k +
    (if k = 2 ^ s - 1 then c (2 ^ s - 1) else 0)

lemma Fa_add (q : ℕ) (a b : ℕ → BinField s) (γ : BinField s) :
    Fa q (fun k => a k + b k) γ = Fa q a γ + Fa q b γ := by
  unfold Fa; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring

lemma Fa_sum {κ : Type*} (q : ℕ) (S : Finset κ) (a : κ → ℕ → BinField s) (γ : BinField s) :
    Fa q (fun k => ∑ i ∈ S, a i k) γ = ∑ i ∈ S, Fa q (a i) γ := by
  unfold Fa; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

lemma Fa_single (q k₀ : ℕ) (hk : k₀ < q) (v : BinField s) (γ : BinField s) :
    Fa q (fun k => if k = k₀ then v else 0) γ = v * γ ^ k₀ := by
  unfold Fa
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

lemma reps_union : cosetReps s = (Finset.Ico 1 (2 ^ s - 1)).filter (IsCosetRep s) ∪ {2 ^ s - 1} := rfl

lemma reps_disj : Disjoint ((Finset.Ico 1 (2 ^ s - 1)).filter (IsCosetRep s)) {2 ^ s - 1} := by
  rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_Ico]; omega

lemma repr39 (hs : 1 ≤ s) (c₀ : ZMod 2) (c : ℕ → BinField s) (γ : BinField s) :
    algebraMap (ZMod 2) (BinField s) c₀ +
        ∑ i ∈ cosetReps s, trL (cosetSize s i) (c i * γ ^ i) =
      Fa (2 ^ s) (coef39 s c₀ c) γ := by
  have hq : 2 ^ s - 1 < 2 ^ s := by have := Nat.one_le_two_pow (n := s); omega
  unfold coef39
  rw [Fa_add, Fa_add, Fa_sum, Fa_single _ _ _ (by positivity), Fa_single _ _ _ hq, pow_zero, mul_one,
    reps_union, Finset.sum_union (reps_disj s), Finset.sum_singleton, cosetSize_top s hs]
  have htop : trL 1 (c (2 ^ s - 1) * γ ^ (2 ^ s - 1)) = c (2 ^ s - 1) * γ ^ (2 ^ s - 1) := by
    simp [trL]
  rw [htop, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_filter, Finset.mem_Ico] at hi
  exact repr_T s hs i hi.1.1 hi.1.2 (c i) γ

lemma coefT_other (hs : 1 ≤ s) (i i' : ℕ) (hi : IsCosetRep s i) (hi' : IsCosetRep s i')
    (hilt : i < 2 ^ s - 1) (hi'lt : i' < 2 ^ s - 1) (hne : i' ≠ i) (v : BinField s) :
    coefT s i' (cosetSize s i') v i = 0 := by
  unfold coefT
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_neg]
  intro h
  exact hne (rep_unique s hs i i' j hi hi' hilt hi'lt hj h).symm

lemma coefT_top (i : ℕ) (v : BinField s) (hs : 1 ≤ s) :
    coefT s i (cosetSize s i) v (2 ^ s - 1) = 0 := by
  have h2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  unfold coefT
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro h
  have := Nat.mod_lt (i * 2 ^ j) (show 2 ^ s - 1 > 0 by omega)
  omega

lemma coef39_at (hs : 1 ≤ s) (c₀ : ZMod 2) (c : ℕ → BinField s) (k : ℕ) (hk : k ∈ cosetReps s) :
    coef39 s c₀ c k = c k := by
  have h2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  unfold coef39
  rw [reps_union, Finset.mem_union, Finset.mem_singleton] at hk
  rcases hk with hk | hk
  · have hk' := hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk'
    rw [if_neg (by omega), if_neg (by omega), zero_add, add_zero]
    rw [Finset.sum_eq_single k]
    · exact coefT_n s hs k hk'.1.2 (c k)
    · intro i hi hne
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      exact coefT_other s hs k i hk'.2 hi.2 hk'.1.2 hi.1.2 hne (c i)
    · intro h; exact absurd hk h
  · subst hk
    rw [if_neg (by omega), if_pos rfl, zero_add]
    rw [Finset.sum_eq_zero (fun i _ => coefT_top s i (c i) hs), zero_add]

end T39

end T36


open T36 in
/-- **Theorem 3.9** (arXiv:2608.09727v1, p. 21). For `q = 2^s`, `s ≥ 1`, every `c₀ ∈ F_2` and every
coefficient family `(c_i)_{i ∈ Γ}` with `c_i ∈ F_{2^{ℓ_i}}`, the single-qudit real-phase gate
`|γ⟩ ↦ (-1)^{f(γ)}|γ⟩`, `f(γ) = c₀ + Σ_{i ∈ Γ} tr_{F_{2^{ℓ_i}}/F_2}(c_i γ^i)`, expanded in any
`F_2`-basis `B`, lies in exactly the `max_{i ∈ Γ, c_i ≠ 0} wt(i)`-th level (level `0` = scalars
when every `c_i = 0`). `Γ` contains `q - 1` as its own coset (reading). -/
theorem solution (s : ℕ) (hs : 1 ≤ s) (c₀ : ZMod 2) (c : ℕ → BinField s)
    (hc : ∀ i ∈ cosetReps s, c i ^ (2 ^ cosetSize s i) = c i)
    (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) :
    InExactLevel
      (quditSignGate B fun γ =>
        toBit (algebraMap (ZMod 2) (BinField s) c₀ +
          ∑ i ∈ cosetReps s, trL (cosetSize s i) (c i * γ ^ i)))
      (((cosetReps s).filter fun i => c i ≠ 0).sup binWt) := by
  have hq2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  set D := ((cosetReps s).filter fun i => c i ≠ 0).sup binWt with hD
  set Ψ : BinField s → BinField s := fun γ => algebraMap (ZMod 2) (BinField s) c₀ +
    ∑ i ∈ cosetReps s, trL (cosetSize s i) (c i * γ ^ i) with hΨ
  have h01 : ∀ γ, Ψ γ = 0 ∨ Ψ γ = 1 := by
    intro γ
    exact add01 s (algebraMap01 s c₀) (sum01 s _ _ (fun i hi =>
      trL_01 s _ _ (frob_fix' s hs i (c i) (hc i hi) γ)))
  set L : (Fin s → ZMod 2) → BinField s := quditVal B with hL
  have hLadd : ∀ x y, L (x + y) = L x + L y := by
    intro x y; simp only [hL, quditVal, map_add]
  have hLs : Function.Surjective L := by
    intro γ; exact ⟨B.equivFun γ, by simp [hL, quditVal]⟩
  have hgate : (quditSignGate B fun γ => toBit (algebraMap (ZMod 2) (BinField s) c₀ +
      ∑ i ∈ cosetReps s, trL (cosetSize s i) (c i * γ ^ i))) =
      signGate (fun b => (fun γ => toBit (Ψ γ)) (L b)) := rfl
  have key : ∀ d, DegLe (fun b => (fun γ => toBit (Ψ γ)) (L b)) d ↔ DegV Ψ d := by
    intro d
    exact (transfer L hLadd hLs d (fun γ => toBit (Ψ γ))).trans (toBit_transfer d Ψ h01)
  have hlt : ∀ i ∈ cosetReps s, i < 2 ^ s := by
    intro i hi
    rw [reps_union, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hi
    omega
  have hupper : DegV Ψ D := by
    apply DegV_add
    · exact DegV_const D _
    · apply DegV_sum
      intro i hi
      by_cases hci : c i = 0
      · have e : (fun γ : BinField s => trL (cosetSize s i) (c i * γ ^ i)) = fun _ => 0 := by
          funext γ; rw [hci, zero_mul]; unfold trL
          exact Finset.sum_eq_zero (fun j _ => zero_pow (by positivity))
        rw [e]; exact DegV_const D 0
      · have hwi : binWt i ≤ D := Finset.le_sup (f := binWt) (Finset.mem_filter.mpr ⟨hi, hci⟩)
        apply DegV_mono' _ hwi
        have e : (fun γ : BinField s => trL (cosetSize s i) (c i * γ ^ i)) =
            fun γ => ∑ j ∈ Finset.range (cosetSize s i), frobHom j (c i * γ ^ i) := by
          funext γ; simp only [trL, frobHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [e]
        apply DegV_sum
        intro j _
        exact DegV_addHom (frobHom j) _ _ (DegV_smul (c i) _ _ (DegV_pow i))
  rw [hgate]
  rcases Nat.eq_zero_or_pos D with hw | hw
  · rw [hw]
    exact ⟨(level0 _).2 ((key 0).2 (hw ▸ hupper)), fun j hj => by omega⟩
  · refine ⟨(levelA _ hw _).2 ((key _).2 hupper), fun j hj => ?_⟩
    have hne : ((cosetReps s).filter fun i => c i ≠ 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [hD, he, Finset.sup_empty] at hw
      exact absurd hw (lt_irrefl 0)
    obtain ⟨i₀, hi₀, hwi₀⟩ := Finset.exists_mem_eq_sup _ hne binWt
    rw [Finset.mem_filter] at hi₀
    have hlow : ¬ DegV Ψ j := by
      intro hDg
      have hD' : DegV (Fa (2 ^ s) (coef39 s c₀ c)) j := by
        rw [DegV_congr (fun γ => (repr39 s hs c₀ c γ).symm)]; exact hDg
      have := KL (2 ^ s) (card_F s hs) j _ hD' i₀ (hlt i₀ hi₀.1) (by rw [← hwi₀]; omega)
      rw [coef39_at s hs c₀ c i₀ hi₀.1] at this
      exact hi₀.2 this
    intro hmem
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      exact hlow ((key 0).1 ((level0 _).1 hmem))
    · exact hlow ((key j).1 ((levelA j hj0 _).1 hmem))
