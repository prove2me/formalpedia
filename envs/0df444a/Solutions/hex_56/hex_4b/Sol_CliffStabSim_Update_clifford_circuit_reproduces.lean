-- Prove2me | solution 1 for CliffStabSim.Update.clifford_circuit_reproduces
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T08:45:54.577629+00:00
-- url     : https://prove2.me/submissions/22c31219-aa80-47fc-b966-15edde149980

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Matrix
open CliffStabSim.Update
open scoped ComplexOrder

namespace B1P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(-1)^{val a}` for `a ∈ F₂`. -/
noncomputable def sg (a : ZMod 2) : ℂ := (-1 : ℂ) ^ (ZMod.val a)

lemma val_one2 : ZMod.val (1 : ZMod 2) = 1 := rfl

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_one : sg 1 = -1 := by simp [sg, val_one2]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [sg_zero]
  · simp [sg_zero, sg_one]
  · simp [sg_zero, sg_one]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sg_zero, sg_one]; norm_num

lemma sg_cases (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · left; exact sg_zero
  · right; exact sg_one

lemma star_sg (a : ZMod 2) : star (sg a) = sg a := by
  rcases sg_cases a with h | h <;> rw [h] <;> simp

lemma pZ_eq (z : ι → ZMod 2) :
    GoodQLTC.pauliZ z = Matrix.diagonal (fun b => sg (z ⬝ᵥ b)) := by
  ext b' b
  by_cases h : b' = b
  · subst h; simp [GoodQLTC.pauliZ, sg]
  · simp [GoodQLTC.pauliZ, h]

omit [Fintype ι] [DecidableEq ι] in
lemma add_self_fn (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = t
  fin_cases t <;> rfl

lemma pX_mul (x y : ι → ZMod 2) :
    GoodQLTC.pauliX x * GoodQLTC.pauliX y = GoodQLTC.pauliX (x + y) := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (b + y)]
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm y x]

lemma pX_zero : GoodQLTC.pauliX (0 : ι → ZMod 2) = 1 := by
  ext b' b
  simp [GoodQLTC.pauliX, Matrix.one_apply]

lemma pZ_zero : GoodQLTC.pauliZ (0 : ι → ZMod 2) = 1 := by
  rw [pZ_eq]
  simp [sg]

lemma pX_mul_self (x : ι → ZMod 2) : GoodQLTC.pauliX x * GoodQLTC.pauliX x = 1 := by
  rw [pX_mul, add_self_fn, pX_zero]

lemma pZ_mul (z w : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliZ w = GoodQLTC.pauliZ (z + w) := by
  rw [pZ_eq, pZ_eq, pZ_eq, Matrix.diagonal_mul_diagonal]
  congr 1
  ext b
  rw [add_dotProduct, sg_add]

lemma pZ_mul_self (z : ι → ZMod 2) : GoodQLTC.pauliZ z * GoodQLTC.pauliZ z = 1 := by
  rw [pZ_mul, add_self_fn, pZ_zero]

lemma pX_ct (x : ι → ZMod 2) : (GoodQLTC.pauliX x)ᴴ = GoodQLTC.pauliX x := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : b' = b + x
  · have h2 : b = b' + x := by rw [h, add_assoc, add_self_fn, add_zero]
    rw [if_pos h2, if_pos h, star_one]
  · have h2 : ¬ b = b' + x := by
      intro h2; apply h; rw [h2, add_assoc, add_self_fn, add_zero]
    rw [if_neg h2, if_neg h, star_zero]

lemma pZ_ct (z : ι → ZMod 2) : (GoodQLTC.pauliZ z)ᴴ = GoodQLTC.pauliZ z := by
  rw [pZ_eq, Matrix.diagonal_conjTranspose]
  congr 1
  ext b
  simp [star_sg]

lemma pZ_pX (z x : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliX x
      = sg (z ⬝ᵥ x) • (GoodQLTC.pauliX x * GoodQLTC.pauliZ z) := by
  rw [pZ_eq]
  ext b' b
  rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [GoodQLTC.pauliX, Matrix.of_apply, smul_eq_mul]
  by_cases h : b' = b + x
  · subst h
    rw [dotProduct_add, sg_add]
    simp only [if_true]
    ring
  · simp [h]

variable {n : ℕ}

lemma pXZ_mul_ct (x z : Fin n → ZMod 2) : pauliXZ x z * (pauliXZ x z)ᴴ = 1 := by
  unfold pauliXZ
  rw [Matrix.conjTranspose_mul, pX_ct, pZ_ct, Matrix.mul_assoc,
    ← Matrix.mul_assoc (GoodQLTC.pauliZ z), pZ_mul_self, Matrix.one_mul, pX_mul_self]

lemma pXZ_mul (x z y w : Fin n → ZMod 2) :
    pauliXZ x z * pauliXZ y w = sg (z ⬝ᵥ y) • pauliXZ (x + y) (z + w) := by
  unfold pauliXZ
  calc GoodQLTC.pauliX x * GoodQLTC.pauliZ z * (GoodQLTC.pauliX y * GoodQLTC.pauliZ w)
      = GoodQLTC.pauliX x * (GoodQLTC.pauliZ z * GoodQLTC.pauliX y) * GoodQLTC.pauliZ w := by
        simp only [Matrix.mul_assoc]
    _ = GoodQLTC.pauliX x * (sg (z ⬝ᵥ y) • (GoodQLTC.pauliX y * GoodQLTC.pauliZ z))
          * GoodQLTC.pauliZ w := by rw [pZ_pX]
    _ = sg (z ⬝ᵥ y) • ((GoodQLTC.pauliX x * GoodQLTC.pauliX y)
          * (GoodQLTC.pauliZ z * GoodQLTC.pauliZ w)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = sg (z ⬝ᵥ y) • (GoodQLTC.pauliX (x + y) * GoodQLTC.pauliZ (z + w)) := by
        rw [pX_mul, pZ_mul]

lemma pXZ_sq (x z : Fin n → ZMod 2) : pauliXZ x z * pauliXZ x z = sg (z ⬝ᵥ x) • 1 := by
  rw [pXZ_mul, add_self_fn, add_self_fn]
  unfold pauliXZ
  rw [pX_zero, pZ_zero, Matrix.one_mul]

lemma I_pow_star_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow]
  have : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]; simp
  rw [this, one_pow]

lemma pauli_mul_ct {E : Op n} (hE : IsPauli E) : E * Eᴴ = 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul_ct,
    mul_comm, I_pow_star_mul, one_smul]

lemma sign_mul {s t : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

lemma pauli_sq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ E * E = s • 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  refine ⟨Complex.I ^ k * Complex.I ^ k * sg (z ⬝ᵥ x), ?_, ?_⟩
  · have h1 : Complex.I ^ k * Complex.I ^ k = (-1) ^ k := by
      rw [← mul_pow, Complex.I_mul_I]
    rw [h1]
    exact sign_mul (neg_one_pow_eq_or ℂ k) (sg_cases _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_sq, smul_smul]

lemma pauli_comm {P Q : Op n} (hP : IsPauli P) (hQ : IsPauli Q) :
    ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ P * Q = u • (Q * P) := by
  obtain ⟨a, x, z, rfl⟩ := hP
  obtain ⟨b, y, w, rfl⟩ := hQ
  refine ⟨sg (z ⬝ᵥ y) * sg (w ⬝ᵥ x), sign_mul (sg_cases _) (sg_cases _), ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul]
  rw [add_comm y x, add_comm w z]
  have hw : sg (w ⬝ᵥ x) * sg (w ⬝ᵥ x) = 1 := by
    rcases sg_cases (w ⬝ᵥ x) with h | h <;> rw [h] <;> norm_num
  congr 1
  linear_combination (-(Complex.I ^ a * Complex.I ^ b * sg (z ⬝ᵥ y))) * hw

lemma isPauli_one : IsPauli (1 : Op n) :=
  ⟨0, 0, 0, by simp [pauliXZ, pX_zero, pZ_zero]⟩

lemma clifford_unitary {C : Op n} (hC : IsClifford C) : C * Cᴴ = 1 := by
  have hQ := hC 1 isPauli_one
  rw [Matrix.mul_one] at hQ
  have hQh : (C * Cᴴ)ᴴ = C * Cᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQQ : (C * Cᴴ) * (C * Cᴴ) = 1 := by
    have := pauli_mul_ct hQ
    rwa [hQh] at this
  have hpsd : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hpd : (1 + C * Cᴴ).PosDef := Matrix.PosDef.one.add_posSemidef hpsd
  have hunit : IsUnit (1 + C * Cᴴ) := hpd.isUnit
  have h0 : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 0 := by
    have : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 1 - (C * Cᴴ) * (C * Cᴴ) := by noncomm_ring
    rw [this, hQQ, sub_self]
  have h1 := hunit.mul_right_eq_zero.mp h0
  exact (sub_eq_zero.mp h1).symm

/-- A Pauli operator equals `s` times its adjoint for a sign `s`. -/
lemma pauli_ct_eq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ Eᴴ = s • E := by
  obtain ⟨s, hs, hsq⟩ := pauli_sq hE
  refine ⟨s, hs, ?_⟩
  have hEE : Eᴴ * E = 1 := mul_eq_one_comm.mp (pauli_mul_ct hE)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : E * (s • E) = 1 := by rw [Matrix.mul_smul, hsq, smul_smul, hss, one_smul]
  calc Eᴴ = Eᴴ * (E * (s • E)) := by rw [h1, Matrix.mul_one]
    _ = (Eᴴ * E) * (s • E) := by rw [Matrix.mul_assoc]
    _ = s • E := by rw [hEE, Matrix.one_mul]


/-! ### Closure properties of the Pauli group -/

lemma sg_eq_I_pow (a : ZMod 2) : ∃ t : ℕ, sg a = Complex.I ^ t := by
  rcases sg_cases a with h | h
  · exact ⟨0, by rw [h, pow_zero]⟩
  · exact ⟨2, by rw [h, Complex.I_sq]⟩

lemma isPauli_mul {P Q : Op n} (hP : IsPauli P) (hQ : IsPauli Q) : IsPauli (P * Q) := by
  obtain ⟨a, x, z, rfl⟩ := hP
  obtain ⟨b, y, w, rfl⟩ := hQ
  obtain ⟨t, ht⟩ := sg_eq_I_pow (z ⬝ᵥ y)
  refine ⟨a + b + t, x + y, z + w, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul, smul_smul, ht, pow_add, pow_add]

lemma pXZ_ct (x z : Fin n → ZMod 2) : (pauliXZ x z)ᴴ = sg (z ⬝ᵥ x) • pauliXZ x z := by
  unfold pauliXZ
  rw [Matrix.conjTranspose_mul, pX_ct, pZ_ct, pZ_pX]

lemma star_I_pow (a : ℕ) : star (Complex.I ^ a) = Complex.I ^ (3 * a) := by
  rw [star_pow, Complex.star_def, Complex.conj_I, pow_mul]
  congr 1
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]

lemma isPauli_ct {P : Op n} (hP : IsPauli P) : IsPauli Pᴴ := by
  obtain ⟨a, x, z, rfl⟩ := hP
  obtain ⟨t, ht⟩ := sg_eq_I_pow (z ⬝ᵥ x)
  refine ⟨3 * a + t, x, z, ?_⟩
  rw [Matrix.conjTranspose_smul, pXZ_ct, smul_smul, star_I_pow, ht, pow_add]

lemma isPauli_sign {P : Op n} (hP : IsPauli P) {s : ℂ} (hs : s = 1 ∨ s = -1) : IsPauli (s • P) := by
  obtain ⟨a, x, z, rfl⟩ := hP
  rcases hs with rfl | rfl
  · rw [one_smul]; exact ⟨a, x, z, rfl⟩
  · refine ⟨a + 2, x, z, ?_⟩
    rw [smul_smul, pow_add, Complex.I_sq]; ring_nf

lemma pauli_ctmul {E : Op n} (hE : IsPauli E) : Eᴴ * E = 1 := mul_eq_one_comm.mp (pauli_mul_ct hE)

/-- Conjugating a Pauli by a Pauli gives the same Pauli up to sign. -/
lemma pauli_conj {A X : Op n} (hA : IsPauli A) (hX : IsPauli X) :
    ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ A * X * Aᴴ = u • X := by
  obtain ⟨u, hu, h⟩ := pauli_comm hA hX
  refine ⟨u, hu, ?_⟩
  rw [h, Matrix.smul_mul, Matrix.mul_assoc, pauli_mul_ct hA, Matrix.mul_one]

/-! ### Operators commuting with every Pauli are scalars -/

lemma isPauli_pX (x : Fin n → ZMod 2) : IsPauli (GoodQLTC.pauliX x) :=
  ⟨0, x, 0, by simp [pauliXZ, pZ_zero]⟩

lemma isPauli_pZ (z : Fin n → ZMod 2) : IsPauli (GoodQLTC.pauliZ z) :=
  ⟨0, 0, z, by simp [pauliXZ, pX_zero]⟩

lemma scalar_of_comm {M : Op n} (h : ∀ F : Op n, IsPauli F → M * F = F * M) :
    M = M 0 0 • (1 : Op n) := by
  have hoff : ∀ b' b : Fin n → ZMod 2, b' ≠ b → M b' b = 0 := by
    intro b' b hne
    obtain ⟨q, hq⟩ : ∃ q, b' q ≠ b q := by
      by_contra hcon; push Not at hcon; exact hne (funext hcon)
    have hc := congrFun (congrFun (h _ (isPauli_pZ (Pi.single q 1))) b') b
    rw [pZ_eq, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    have e1 : (Pi.single q (1 : ZMod 2)) ⬝ᵥ b = b q := by simp [dotProduct, Pi.single_apply]
    have e2 : (Pi.single q (1 : ZMod 2)) ⬝ᵥ b' = b' q := by simp [dotProduct, Pi.single_apply]
    rw [e1, e2] at hc
    have hsg : sg (b q) ≠ sg (b' q) := by
      rcases zmod2_cases (b q) with h1 | h1 <;> rcases zmod2_cases (b' q) with h2 | h2
      · exact absurd (h2.trans h1.symm) hq
      · rw [h1, h2, sg_zero, sg_one]; norm_num
      · rw [h1, h2, sg_zero, sg_one]; norm_num
      · exact absurd (h2.trans h1.symm) hq
    have : M b' b * (sg (b q) - sg (b' q)) = 0 := by rw [mul_sub, hc]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hsg
  have hdiag : ∀ b : Fin n → ZMod 2, M b b = M 0 0 := by
    intro b
    have hc := congrFun (congrFun (h _ (isPauli_pX b)) b) 0
    simp only [GoodQLTC.pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul] at hc
    rw [Finset.sum_ite_eq' Finset.univ] at hc
    simp only [Finset.mem_univ, if_true, zero_add] at hc
    rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg (fun hb => hj (by
      have := congrArg (· + b) hb
      simp only [add_assoc, add_self_fn, add_zero] at this
      exact this.symm))) (by simp)] at hc
    simp only [zero_add, if_true] at hc
    exact hc
  ext b' b
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hb : b' = b
  · subst hb; rw [if_pos rfl, mul_one, hdiag]
  · rw [if_neg hb, mul_zero, hoff b' b hb]

/-! ### The adjoint of a Clifford is Clifford -/

lemma pXZ_apply (x z b' b : Fin n → ZMod 2) :
    pauliXZ x z b' b = if b' = b + x then sg (z ⬝ᵥ b) else 0 := by
  unfold pauliXZ
  rw [pZ_eq, Matrix.mul_diagonal]
  simp only [GoodQLTC.pauliX, Matrix.of_apply]
  split_ifs <;> simp

/-- Indexing of the Pauli group. -/
noncomputable def pau (i : Fin 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Op n :=
  (Complex.I ^ (i.1 : ℕ)) • pauliXZ i.2.1 i.2.2

lemma isPauli_iff (P : Op n) : IsPauli P ↔ ∃ i, P = pau i := by
  constructor
  · rintro ⟨k, x, z, rfl⟩
    refine ⟨(⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, x, z), ?_⟩
    simp only [pau]
    have hk : Complex.I ^ k = Complex.I ^ (k % 4) := by
      conv_lhs => rw [← Nat.mod_add_div k 4]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
    rw [hk]
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2.1, i.2.2, rfl⟩

lemma I_pow_inj (k k' : Fin 4) (h : Complex.I ^ (k : ℕ) = Complex.I ^ (k' : ℕ)) : k = k' := by
  fin_cases k <;> fin_cases k' <;> simp_all [pow_succ, Complex.ext_iff] <;> norm_num at h

lemma pau_inj : Function.Injective (pau (n := n)) := by
  rintro ⟨k, x, z⟩ ⟨k', x', z'⟩ h
  have hI : ∀ k : Fin 4, Complex.I ^ (k : ℕ) ≠ 0 := fun k => pow_ne_zero _ Complex.I_ne_zero
  have h1 := congrFun (congrFun h x) 0
  simp only [pau, Matrix.smul_apply, pXZ_apply, smul_eq_mul, zero_add, if_true, dotProduct_zero,
    sg_zero, mul_one] at h1
  have hx : x = x' := by
    by_contra hne
    rw [if_neg hne, mul_zero] at h1
    exact hI k h1
  subst hx
  rw [if_pos rfl, mul_one] at h1
  have hk := I_pow_inj k k' h1
  subst hk
  have hz : z = z' := by
    funext q
    have h2 := congrFun (congrFun h (Pi.single q 1 + x)) (Pi.single q 1)
    simp only [pau, Matrix.smul_apply, pXZ_apply, smul_eq_mul, if_pos rfl] at h2
    have h3 := mul_left_cancel₀ (hI k) h2
    have e1 : z ⬝ᵥ (Pi.single q (1 : ZMod 2)) = z q := by simp [dotProduct, Pi.single_apply]
    have e2 : z' ⬝ᵥ (Pi.single q (1 : ZMod 2)) = z' q := by simp [dotProduct, Pi.single_apply]
    rw [e1, e2] at h3
    rcases zmod2_cases (z q) with ha | ha <;> rcases zmod2_cases (z' q) with hb | hb
    · rw [ha, hb]
    · rw [ha, hb, sg_zero, sg_one] at h3; norm_num at h3
    · rw [ha, hb, sg_zero, sg_one] at h3; norm_num at h3
    · rw [ha, hb]
  subst hz
  rfl

lemma clifford_ct {C : Op n} (hC : IsClifford C) : IsClifford Cᴴ := by
  have hU := clifford_unitary hC
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
  have hex : ∀ i : Fin 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2), ∃ j, pau j = C * pau i * Cᴴ := by
    intro i
    obtain ⟨j, hj⟩ := (isPauli_iff _).1 (hC _ ((isPauli_iff _).2 ⟨i, rfl⟩))
    exact ⟨j, hj.symm⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply pau_inj
    have := hf i
    rw [hij, hf j] at this
    have h2 := congrArg (fun A => Cᴴ * A * C) this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one] at h2
    exact h2.symm
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro P hP
  obtain ⟨j, rfl⟩ := (isPauli_iff _).1 hP
  obtain ⟨i, hi⟩ := hsurj j
  rw [Matrix.conjTranspose_conjTranspose, ← hi, hf i]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one]
  exact (isPauli_iff _).2 ⟨i, rfl⟩

/-! ### The key lemma -/

lemma right_cancel_unitary {A X Y : Op n} (hA : A * Aᴴ = 1) (h : X * A = Y * A) : X = Y := by
  have := congrArg (· * Aᴴ) h
  simp only [Matrix.mul_assoc, hA, Matrix.mul_one] at this
  exact this

lemma scalar_eq {a b : ℂ} (h : a • (1 : Op n) = b • (1 : Op n)) : a = b := by
  have := congrFun (congrFun h 0) 0
  simpa using this

lemma mcl {A : Op n} (h : A * Aᴴ = 1) (X : Op n) : A * (Aᴴ * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

lemma mcl' {A : Op n} (h : Aᴴ * A = 1) (X : Op n) : Aᴴ * (A * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

lemma key {C D : Op n} (hC : IsClifford C) (hDu : D * Dᴴ = 1)
    (hDn : ∀ F, IsPauli F → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * F * Dᴴ = s • F)
    (hDc : ∀ F, IsPauli F → D * gcomm Cᴴ F = gcomm Cᴴ F * D) :
    gcomm C D = 1 ∨ gcomm C D = -1 := by
  have hU := clifford_unitary hC
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
  have hDu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hDu
  have hsq : ∀ s : ℂ, (s = 1 ∨ s = -1) → s * s = 1 := by
    intro s hs; rcases hs with rfl | rfl <;> norm_num
  have hstar : ∀ s : ℂ, (s = 1 ∨ s = -1) → star s = s := by
    intro s hs; rcases hs with rfl | rfl <;> simp
  -- `D F = s F D`
  have hcomm : ∀ F, IsPauli F → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * F = s • (F * D) := by
    intro F hF
    obtain ⟨s, hs, h⟩ := hDn F hF
    refine ⟨s, hs, ?_⟩
    calc D * F = D * F * (Dᴴ * D) := by rw [hDu', Matrix.mul_one]
      _ = (D * F * Dᴴ) * D := by simp only [Matrix.mul_assoc]
      _ = s • (F * D) := by rw [h, Matrix.smul_mul]
  set K := gcomm C D with hKdef
  have hK : ∀ F, IsPauli F → K * F = F * K := by
    intro F hF
    set F' := Cᴴ * F * C with hF'def
    have hF' : IsPauli F' := by
      have := clifford_ct hC F hF
      rwa [Matrix.conjTranspose_conjTranspose] at this
    obtain ⟨s₁, hs₁, e₁⟩ := hcomm F hF
    obtain ⟨s₂, hs₂, e₂⟩ := hcomm F' hF'
    -- `D Fᴴ = s₁ Fᴴ D`
    have e₄ : D * Fᴴ = s₁ • (Fᴴ * D) := by
      have h := congrArg Matrix.conjTranspose e₁
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hstar s₁ hs₁] at h
      -- h : Fᴴ * Dᴴ = s₁ • (Dᴴ * Fᴴ)
      have h2 := congrArg (fun X => D * X * D) h
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hDu', Matrix.mul_one,
        mcl hDu] at h2
      exact h2
    -- `Dᴴ F = s₁ F Dᴴ`
    have e₃ : Dᴴ * F = s₁ • (F * Dᴴ) := by
      have h2 := congrArg (fun X => Dᴴ * X * Dᴴ) e₁
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hDu, Matrix.mul_one,
        mcl' hDu'] at h2
      -- h2 : F * Dᴴ = s₁ • (Dᴴ * F)
      rw [h2, smul_smul, hsq s₁ hs₁, one_smul]
    have hg : gcomm Cᴴ F = F' * Fᴴ := by
      simp only [gcomm, hF'def, Matrix.conjTranspose_conjTranspose]
    have hc := hDc F hF
    rw [hg] at hc
    have hss : s₁ * s₂ = 1 := by
      have h1 : D * (F' * Fᴴ) = (s₂ * s₁) • (F' * Fᴴ * D) := by
        rw [← Matrix.mul_assoc, e₂, Matrix.smul_mul, Matrix.mul_assoc, e₄, Matrix.mul_smul, smul_smul,
          ← Matrix.mul_assoc]
      rw [hc] at h1
      have hinv : (F' * Fᴴ * D) * (F' * Fᴴ * D)ᴴ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hF1 := pauli_mul_ct hF'
        have hF2 := pauli_ctmul hF
        simp only [Matrix.mul_assoc, mcl hDu, mcl' hF2]
        exact hF1
      have h2 := congrArg (· * (F' * Fᴴ * D)ᴴ) h1
      simp only [Matrix.smul_mul, hinv] at h2
      have := scalar_eq (a := 1) (b := s₂ * s₁) (by rw [one_smul]; exact h2)
      rw [mul_comm]; exact this.symm
    -- now compute
    have hCF : Cᴴ * F = F' * Cᴴ := by
      rw [hF'def, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hCF' : C * F' = F * C := by
      rw [hF'def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    calc K * F = C * (D * (Cᴴ * (Dᴴ * F))) := by rw [hKdef, gcomm]; simp only [Matrix.mul_assoc]
      _ = s₁ • (C * (D * ((Cᴴ * F) * Dᴴ))) := by
          rw [e₃]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = s₁ • (C * ((D * F') * (Cᴴ * Dᴴ))) := by rw [hCF]; simp only [Matrix.mul_assoc]
      _ = (s₁ * s₂) • ((C * F') * (D * (Cᴴ * Dᴴ))) := by
          rw [e₂]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
      _ = F * K := by
          rw [hss, one_smul, hCF', hKdef, gcomm]; simp only [Matrix.mul_assoc]
  have hKs := scalar_of_comm hK
  set κ := K 0 0 with hκ
  -- `D²` is a scalar
  have hD2 : D * D = (D * D) 0 0 • (1 : Op n) := by
    apply scalar_of_comm
    intro F hF
    obtain ⟨s, hs, e⟩ := hcomm F hF
    calc D * D * F = D * (D * F) := by rw [Matrix.mul_assoc]
      _ = D * (s • (F * D)) := by rw [e]
      _ = s • ((D * F) * D) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (s * s) • (F * D * D) := by rw [e, Matrix.smul_mul, smul_smul]
      _ = F * (D * D) := by rw [hsq s hs, one_smul, Matrix.mul_assoc]
  set d := (D * D) 0 0 with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : (D * D) * (D * D)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc, mcl hDu]
      exact hDu
    rw [hD2, h0, zero_smul, Matrix.zero_mul] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  have hCDC : C * D * Cᴴ = κ • D := by
    have : K * D = C * D * Cᴴ := by
      rw [hKdef, gcomm, Matrix.mul_assoc _ Dᴴ, hDu', Matrix.mul_one]
    rw [← this, hKs, Matrix.smul_mul, Matrix.one_mul]
  have hκ2 : κ * κ = 1 := by
    have h1 : C * (D * D) * Cᴴ = (κ * κ) • (D * D) := by
      calc C * (D * D) * Cᴴ = (C * D * Cᴴ) * (C * D * Cᴴ) := by
            simp only [Matrix.mul_assoc, mcl' hU']
        _ = (κ * κ) • (D * D) := by rw [hCDC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hD2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, smul_smul] at h1
    have := scalar_eq h1
    have h2 : d * 1 = d * (κ * κ) := by rw [mul_one]; linear_combination this
    exact (mul_left_cancel₀ hd0 h2).symm
  have hκpm : κ = 1 ∨ κ = -1 := by
    have : (κ - 1) * (κ + 1) = 0 := by linear_combination hκ2
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hκpm with h | h
  · left; rw [hKs, h, one_smul]
  · right; rw [hKs, h, neg_smul, one_smul]

/-! ### Dressings by arbitrary Paulis are products of single-qubit dressings -/

/-- `± ∏ D_C(E_i)` for single-qubit Paulis `E_i`. -/
def Wg (C X : Op n) : Prop :=
  ∃ (s : ℂ) (L : List (Op n)), (s = 1 ∨ s = -1) ∧
    (∀ Y ∈ L, ∃ q a b, Y = gcomm (singlePauli q a b) C) ∧ X = s • L.prod

lemma Wg_one (C : Op n) : Wg C 1 := ⟨1, [], Or.inl rfl, by simp, by simp⟩

lemma Wg_mul {C X Y : Op n} (hX : Wg C X) (hY : Wg C Y) {u : ℂ} (hu : u = 1 ∨ u = -1) :
    Wg C (u • X * Y) := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  obtain ⟨t, M, ht, hM, rfl⟩ := hY
  refine ⟨u * s * t, L ++ M, sign_mul (sign_mul hu hs) ht, ?_, ?_⟩
  · intro Z hZ
    rcases List.mem_append.1 hZ with h | h
    · exact hL Z h
    · exact hM Z h
  · rw [List.prod_append, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma Wg_gen (C : Op n) (q : Fin n) (a b : ZMod 2) : Wg C (gcomm (singlePauli q a b) C) :=
  ⟨1, [gcomm (singlePauli q a b) C], Or.inl rfl, fun Y hY => ⟨q, a, b, List.mem_singleton.1 hY⟩,
    by simp⟩

lemma isPauli_single (q : Fin n) (a b : ZMod 2) : IsPauli (singlePauli q a b) :=
  ⟨0, Pi.single q a, Pi.single q b, by simp [singlePauli]⟩

lemma gcomm_isPauli {B C : Op n} (hB : IsPauli B) (hC : IsClifford C) : IsPauli (gcomm B C) := by
  have : gcomm B C = B * (C * Bᴴ * Cᴴ) := by simp only [gcomm, Matrix.mul_assoc]
  rw [this]
  exact isPauli_mul hB (hC _ (isPauli_ct hB))

lemma Wg_isPauli {C X : Op n} (hC : IsClifford C) (hX : Wg C X) : IsPauli X := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  apply isPauli_sign _ hs
  induction L with
  | nil => exact isPauli_one
  | cons Y L ih =>
    rw [List.prod_cons]
    obtain ⟨q, a, b, rfl⟩ := hL Y (List.mem_cons_self)
    exact isPauli_mul (gcomm_isPauli (isPauli_single q a b) hC)
      (ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)))

lemma gcomm_mul {A B C : Op n} (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) :
    gcomm (A * B) C = A * gcomm B C * Aᴴ * gcomm A C := by
  simp only [gcomm, Matrix.conjTranspose_mul, Matrix.mul_assoc, mcl' hA, mcl' hC]

lemma pX_list (L : List (Fin n → ZMod 2)) : (L.map GoodQLTC.pauliX).prod = GoodQLTC.pauliX L.sum := by
  induction L with
  | nil => simp [pX_zero]
  | cons a L ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, pX_mul]

lemma pZ_list (L : List (Fin n → ZMod 2)) : (L.map GoodQLTC.pauliZ).prod = GoodQLTC.pauliZ L.sum := by
  induction L with
  | nil => simp [pZ_zero]
  | cons a L ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, pZ_mul]

lemma pauliXZ_singles (x z : Fin n → ZMod 2) :
    pauliXZ x z = (List.ofFn (fun q => singlePauli q (x q) 0) ++
      List.ofFn (fun q => singlePauli q 0 (z q))).prod := by
  rw [List.prod_append]
  have h1 : List.ofFn (fun q => singlePauli q (x q) (0 : ZMod 2)) =
      (List.ofFn (fun q => Pi.single q (x q))).map GoodQLTC.pauliX := by
    rw [List.map_ofFn]
    congr 1; funext q
    simp [singlePauli, pauliXZ, pZ_zero, Function.comp]
  have h2 : List.ofFn (fun q => singlePauli q (0 : ZMod 2) (z q)) =
      (List.ofFn (fun q => Pi.single q (z q))).map GoodQLTC.pauliZ := by
    rw [List.map_ofFn]
    congr 1; funext q
    simp [singlePauli, pauliXZ, pX_zero, Function.comp]
  rw [h1, h2, pX_list, pZ_list, List.sum_ofFn, List.sum_ofFn, Finset.univ_sum_single,
    Finset.univ_sum_single]
  rfl

lemma Wg_list (C : Op n) (hC : IsClifford C) (L : List (Op n))
    (hL : ∀ Y ∈ L, ∃ q a b, Y = singlePauli q a b) : Wg C (gcomm L.prod C) := by
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp (clifford_unitary hC)
  induction L with
  | nil =>
    rw [List.prod_nil]
    simp only [gcomm, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rw [clifford_unitary hC]; exact Wg_one C
  | cons A L ih =>
    obtain ⟨q, a, b, rfl⟩ := hL A (List.mem_cons_self)
    have ih' := ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ))
    have hA := isPauli_single q a b
    have hLp : IsPauli L.prod := by
      clear ih ih'
      induction L with
      | nil => exact isPauli_one
      | cons B L ih2 =>
        rw [List.prod_cons]
        obtain ⟨q', a', b', rfl⟩ := hL B (List.mem_cons_of_mem _ (List.mem_cons_self))
        exact isPauli_mul (isPauli_single q' a' b') (ih2 (fun Z hZ => by
          rcases List.mem_cons.1 hZ with h | h
          · exact hL Z (h ▸ List.mem_cons_self)
          · exact hL Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
    rw [List.prod_cons, gcomm_mul (pauli_ctmul hA) hU']
    obtain ⟨u, hu, hconj⟩ := pauli_conj hA (gcomm_isPauli hLp hC)
    rw [hconj]
    exact Wg_mul ih' (Wg_gen C q a b) hu

lemma gcomm_smul_I (k : ℕ) (A C : Op n) : gcomm ((Complex.I ^ k) • A) C = gcomm A C := by
  simp only [gcomm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [I_pow_star_mul, one_smul]

lemma Wg_pauli {C F : Op n} (hC : IsClifford C) (hF : IsPauli F) : Wg C (gcomm F C) := by
  obtain ⟨k, x, z, rfl⟩ := hF
  rw [gcomm_smul_I, pauliXZ_singles]
  apply Wg_list C hC
  intro Y hY
  rcases List.mem_append.1 hY with h | h
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.1 h; exact ⟨q, _, _, rfl⟩
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.1 h; exact ⟨q, _, _, rfl⟩

/-! ### Consequences of Eq. (91) -/

section Main

variable (F : FactoredGens n)

lemma factor_cases {U : Op n} (hU : U ∈ factorSet F) : IsPauli U ∨ (IsClifford U ∧ ¬ IsPauli U) := by
  obtain ⟨j, hj⟩ := hU
  rcases F.factor_spec j U hj with h | h
  · exact Or.inl h.1
  · exact Or.inr ⟨h.1, h.2.1⟩

lemma LC_clifford {C : Op n} (hC : C ∈ LC F) : IsClifford C := by
  rcases factor_cases F hC.1 with h | h
  · exact absurd h hC.2
  · exact h.1

lemma pd_isPauli {w : Op n} (hw : w ∈ pauliDressings F) : IsPauli w := by
  obtain ⟨q, a, b, C, hC, rfl⟩ := hw
  exact gcomm_isPauli (isPauli_single q a b) (LC_clifford F hC)

lemma Wg_comm {C : Op n} (hC : C ∈ LC F) {D : Op n} (hD : ∀ w ∈ pauliDressings F, Commute D w)
    {X : Op n} (hX : Wg C X) : Commute D X := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  apply Commute.smul_right
  apply Commute.list_prod_right
  intro Y hY
  obtain ⟨q, a, b, rfl⟩ := hL Y hY
  exact hD _ ⟨q, a, b, C, hC, rfl⟩

lemma gcomm_ct_eq {C G : Op n} (hU : C * Cᴴ = 1) : gcomm Cᴴ G = gcomm (Cᴴ * G * C) C := by
  simp only [gcomm, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    mcl hU, hU, Matrix.mul_one]

lemma Wg_ct {C G : Op n} (hC : IsClifford C) (hG : IsPauli G) : Wg C (gcomm Cᴴ G) := by
  rw [gcomm_ct_eq (clifford_unitary hC)]
  apply Wg_pauli hC
  have := clifford_ct hC G hG
  rwa [Matrix.conjTranspose_conjTranspose] at this

/-- The hypotheses of the key lemma for a dressing. -/
def Good (D : Op n) : Prop :=
  D * Dᴴ = 1 ∧ (∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * G * Dᴴ = s • G) ∧
    ∀ w ∈ pauliDressings F, Commute D w

lemma good_key {C D : Op n} (hC : C ∈ LC F) (hD : Good F D) : gcomm C D = 1 ∨ gcomm C D = -1 :=
  key (LC_clifford F hC) hD.1 hD.2.1 (fun G hG =>
    (Wg_comm F hC hD.2.2 (Wg_ct (LC_clifford F hC) hG)))

variable (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D')
include h91

lemma pauli_good {D : Op n} (hP : IsPauli D) (hc : ∀ w ∈ pauliDressings F, Commute D w) : Good F D :=
  ⟨pauli_mul_ct hP, fun G hG => pauli_conj hP hG, hc⟩

lemma S1 {C w : Op n} (hC : C ∈ LC F) (hw : w ∈ pauliDressings F) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * w * Cᴴ = σ • w := by
  have hP := pd_isPauli F hw
  have hg := good_key F hC (pauli_good F h91 hP (fun w' hw' => h91 w hw w' hw'))
  have hwu := pauli_ctmul hP
  refine ⟨if gcomm C w = 1 then 1 else -1, by split_ifs <;> simp, ?_⟩
  have e : C * w * Cᴴ = gcomm C w * w := by
    simp only [gcomm, Matrix.mul_assoc, hwu, Matrix.mul_one]
  rw [e]
  rcases hg with h | h
  · rw [if_pos h, h, Matrix.one_mul, one_smul]
  · have h' : gcomm C w ≠ 1 := by
      rw [h]; intro h2
      have := congrFun (congrFun h2 0) 0
      simp at this
      norm_num at this
    rw [if_neg h', h, neg_one_smul, Matrix.neg_mul, Matrix.one_mul]

lemma S1_ct {C w : Op n} (hC : C ∈ LC F) (hw : w ∈ pauliDressings F) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * w * Cᴴ = σ • w ∧ Cᴴ * w * C = σ • w := by
  obtain ⟨σ, hσ, h⟩ := S1 F h91 hC hw
  have hU := clifford_unitary (LC_clifford F hC)
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
  refine ⟨σ, hσ, h, ?_⟩
  have h2 := congrArg (fun X => Cᴴ * X * C) h
  simp only [Matrix.mul_assoc, mcl' hU', hU', Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at h2
  -- h2 : w = σ • (Cᴴ * (w * C))
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Matrix.mul_assoc]
  calc Cᴴ * (w * C) = (σ * σ) • (Cᴴ * (w * C)) := by rw [hσ2, one_smul]
    _ = σ • w := by rw [← smul_smul, ← h2]

lemma S1_Wg {C C' X : Op n} (hC : C ∈ LC F) (hC' : C' ∈ LC F) (hX : Wg C' X) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * X * Cᴴ = σ • X ∧ Cᴴ * X * C = σ • X := by
  have hU := clifford_unitary (LC_clifford F hC)
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  have hlist : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * L.prod * Cᴴ = σ • L.prod ∧
      Cᴴ * L.prod * C = σ • L.prod := by
    induction L with
    | nil => exact ⟨1, Or.inl rfl, by simp [hU], by simp [hU']⟩
    | cons Y L ih =>
      obtain ⟨σL, hσL, h1, h2⟩ := ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ))
      obtain ⟨q, a, b, hY⟩ := hL Y List.mem_cons_self
      obtain ⟨σY, hσY, h3, h4⟩ := S1_ct F h91 hC (w := Y) ⟨q, a, b, C', hC', hY⟩
      refine ⟨σY * σL, sign_mul hσY hσL, ?_, ?_⟩
      · rw [List.prod_cons]
        calc C * (Y * L.prod) * Cᴴ = (C * Y * Cᴴ) * (C * L.prod * Cᴴ) := by
              simp only [Matrix.mul_assoc, mcl' hU']
          _ = (σY * σL) • (Y * L.prod) := by
              rw [h3, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      · rw [List.prod_cons]
        calc Cᴴ * (Y * L.prod) * C = (Cᴴ * Y * C) * (Cᴴ * L.prod * C) := by
              simp only [Matrix.mul_assoc, mcl hU]
          _ = (σY * σL) • (Y * L.prod) := by
              rw [h4, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  obtain ⟨σ, hσ, h1, h2⟩ := hlist
  exact ⟨σ, hσ, by rw [Matrix.mul_smul, Matrix.smul_mul, h1, smul_comm],
    by rw [Matrix.mul_smul, Matrix.smul_mul, h2, smul_comm]⟩

lemma comm_ct {X w : Op n} (h : Commute X w) (hX : X * Xᴴ = 1) : Commute Xᴴ w := by
  have hX' : Xᴴ * X = 1 := mul_eq_one_comm.mp hX
  have h1 : X * w = w * X := h.eq
  show Xᴴ * w = w * Xᴴ
  have h2 := congrArg (fun A => Xᴴ * A * Xᴴ) h1
  simp only [Matrix.mul_assoc, mcl' hX', hX, Matrix.mul_one] at h2
  exact h2.symm

lemma good_pauli_pauli {E U : Op n} (hE : IsPauli E) (hU : IsPauli U) : Good F (gcomm E U) := by
  obtain ⟨u, hu, h⟩ := pauli_comm hE hU
  have hg : gcomm E U = u • (1 : Op n) := by
    simp only [gcomm]
    rw [h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc U, pauli_mul_ct hE, Matrix.mul_one,
      pauli_mul_ct hU]
  have hstar : star u = u := by rcases hu with rfl | rfl <;> simp
  have huu : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  rw [hg]
  refine ⟨?_, fun G _ => ⟨1, Or.inl rfl, ?_⟩, fun w _ => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, huu, one_smul, Matrix.one_mul]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, huu]
  · exact (Commute.one_left w).smul_left u

lemma good_pd {w : Op n} (hw : w ∈ pauliDressings F) : Good F w :=
  pauli_good F h91 (pd_isPauli F hw) (fun w' hw' => h91 w hw w' hw')

lemma good_hook_pauli {E U : Op n} (hE : E ∈ LC F) (hU : IsPauli U) : Good F (gcomm E U) := by
  have hEc := LC_clifford F hE
  have hX : Wg E (gcomm U E) := Wg_pauli hEc hU
  have hXp := Wg_isPauli hEc hX
  have hct : gcomm E U = (gcomm U E)ᴴ := by
    simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hct]
  refine pauli_good F h91 (isPauli_ct hXp) (fun w hw => ?_)
  exact comm_ct F h91 (Wg_comm F hE (fun w' hw' => h91 w hw w' hw') hX).symm (pauli_mul_ct hXp)

lemma ct_conj_form {V G : Op n} (hV : V ∈ LC F) (hG : IsPauli G) :
    Wg V (gcomm Vᴴ G) ∧ Vᴴ * G * V = gcomm Vᴴ G * G := by
  refine ⟨Wg_ct (LC_clifford F hV) hG, ?_⟩
  simp only [gcomm, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, pauli_ctmul hG,
    Matrix.mul_one]

lemma conj_form {V G Y : Op n} (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hY : IsPauli Y)
    (h : Vᴴ * G * V = Y * G) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (hσY : V * Y * Vᴴ = σ • Y) :
    V * G * Vᴴ = σ • (Yᴴ * G) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e1 : G = V * (Vᴴ * G * V) * Vᴴ := by simp only [Matrix.mul_assoc, mcl hV, hV, Matrix.mul_one]
  rw [h] at e1
  have e2 : V * (Y * G) * Vᴴ = (V * Y * Vᴴ) * (V * G * Vᴴ) := by
    simp only [Matrix.mul_assoc, mcl' hV']
  rw [e2, hσY, Matrix.smul_mul] at e1
  -- e1 : G = σ • (Y * (V * G * Vᴴ))
  have e3 : Yᴴ * G = σ • (V * G * Vᴴ) := by
    conv_lhs => rw [e1]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, pauli_ctmul hY, Matrix.one_mul]
  rw [e3, smul_smul, hσ2, one_smul]

lemma good_hook_cliff {E U : Op n} (hE : E ∈ LC F) (hU : U ∈ LC F) : Good F (gcomm E U) := by
  have hEu := clifford_unitary (LC_clifford F hE)
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have hUu := clifford_unitary (LC_clifford F hU)
  have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
  have hDct : (gcomm E U)ᴴ = U * E * Uᴴ * Eᴴ := by
    simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨?_, fun G hG => ?_, fun w hw => ?_⟩
  · rw [hDct]
    simp only [gcomm, Matrix.mul_assoc, mcl' hUu', mcl' hEu', mcl hUu, mcl hEu, hEu, hUu]
  · obtain ⟨hY₁, e1⟩ := ct_conj_form F h91 hU hG
    obtain ⟨hY₂, e2⟩ := ct_conj_form F h91 hE hG
    set Y₁ := gcomm Uᴴ G
    set Y₂ := gcomm Eᴴ G
    have hY₁p := Wg_isPauli (LC_clifford F hU) hY₁
    have hY₂p := Wg_isPauli (LC_clifford F hE) hY₂
    obtain ⟨σ₁, hσ₁, -, f1⟩ := S1_Wg F h91 hE hU hY₁
    obtain ⟨σ₂, hσ₂, f2, -⟩ := S1_Wg F h91 hU hU hY₁
    obtain ⟨σ₃, hσ₃, f3, -⟩ := S1_Wg F h91 hU hE hY₂
    obtain ⟨σ₄, hσ₄, f4, -⟩ := S1_Wg F h91 hE hE hY₂
    obtain ⟨u, hu, f5⟩ := pauli_conj hY₁p hY₂p
    have g1 := conj_form F h91 hUu hUu' hY₁p e1 hσ₂ f2
    have g2 := conj_form F h91 hEu hEu' hY₂p e2 hσ₄ f4
    have hσ2 : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
    have hσ4 : σ₄ * σ₄ = 1 := by rcases hσ₄ with rfl | rfl <;> norm_num
    refine ⟨σ₁ * σ₃ * u, sign_mul (sign_mul hσ₁ hσ₃) hu, ?_⟩
    have step1 : Eᴴ * (Uᴴ * G * U) * E = σ₁ • (Y₁ * (Y₂ * G)) := by
      rw [e1]
      calc Eᴴ * (Y₁ * G) * E = (Eᴴ * Y₁ * E) * (Eᴴ * G * E) := by
            simp only [Matrix.mul_assoc, mcl hEu]
        _ = σ₁ • (Y₁ * (Y₂ * G)) := by rw [f1, e2, Matrix.smul_mul]
    have step2 : U * (Y₁ * (Y₂ * G)) * Uᴴ = (σ₃ * u) • (Y₂ * G) := by
      calc U * (Y₁ * (Y₂ * G)) * Uᴴ = (U * Y₁ * Uᴴ) * ((U * Y₂ * Uᴴ) * (U * G * Uᴴ)) := by
            simp only [Matrix.mul_assoc, mcl' hUu']
        _ = (σ₂ * σ₃ * σ₂) • (Y₁ * Y₂ * Y₁ᴴ * G) := by
            rw [f2, f3, g1]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (σ₃ * u) • (Y₂ * G) := by
            rw [f5, Matrix.smul_mul, smul_smul]
            congr 1
            linear_combination (σ₃ * u) * hσ2
    have step3 : E * (Y₂ * G) * Eᴴ = G := by
      calc E * (Y₂ * G) * Eᴴ = (E * Y₂ * Eᴴ) * (E * G * Eᴴ) := by
            simp only [Matrix.mul_assoc, mcl' hEu']
        _ = (σ₄ * σ₄) • (Y₂ * (Y₂ᴴ * G)) := by
            rw [f4, g2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = G := by rw [hσ4, one_smul, ← Matrix.mul_assoc, pauli_mul_ct hY₂p, Matrix.one_mul]
    rw [hDct]
    calc gcomm E U * G * (U * E * Uᴴ * Eᴴ)
        = E * (U * (Eᴴ * (Uᴴ * G * U) * E) * Uᴴ) * Eᴴ := by
          simp only [gcomm, Matrix.mul_assoc]
      _ = (σ₁ * σ₃ * u) • G := by
          rw [step1]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [step2]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [step3, smul_smul, mul_assoc]
  · obtain ⟨σE, hσE, a1, a2⟩ := S1_ct F h91 hE hw
    obtain ⟨σU, hσU, b1, b2⟩ := S1_ct F h91 hU hw
    have hσE2 : σE * σE = 1 := by rcases hσE with rfl | rfl <;> norm_num
    have hσU2 : σU * σU = 1 := by rcases hσU with rfl | rfl <;> norm_num
    have hconj : gcomm E U * w * (gcomm E U)ᴴ = w := by
      rw [hDct]
      calc gcomm E U * w * (U * E * Uᴴ * Eᴴ) = E * (U * (Eᴴ * (Uᴴ * w * U) * E) * Uᴴ) * Eᴴ := by
            simp only [gcomm, Matrix.mul_assoc]
        _ = (σE * σU * σE * σU) • w := by
            rw [b2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
            rw [a2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
            rw [b1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
            rw [a1]; simp only [smul_smul]
            congr 1 <;> ring
        _ = w := by
            rw [show σE * σU * σE * σU = (σE * σE) * (σU * σU) by ring, hσE2, hσU2, one_mul, one_smul]
    have hDu : gcomm E U * (gcomm E U)ᴴ = 1 := by
      rw [hDct]; simp only [gcomm, Matrix.mul_assoc, mcl' hUu', mcl' hEu', mcl hUu, mcl hEu, hEu, hUu]
    have hDu' : (gcomm E U)ᴴ * gcomm E U = 1 := mul_eq_one_comm.mp hDu
    show gcomm E U * w = w * gcomm E U
    calc gcomm E U * w = gcomm E U * w * ((gcomm E U)ᴴ * gcomm E U) := by rw [hDu', Matrix.mul_one]
      _ = (gcomm E U * w * (gcomm E U)ᴴ) * gcomm E U := by simp only [Matrix.mul_assoc]
      _ = w * gcomm E U := by rw [hconj]

lemma good_sq {C' : Op n} (hC' : C' ∈ LC F) : Good F (C'ᴴ * C'ᴴ) := by
  have hu := clifford_unitary (LC_clifford F hC')
  have hu' : C'ᴴ * C' = 1 := mul_eq_one_comm.mp hu
  have hct : (C'ᴴ * C'ᴴ)ᴴ = C' * C' := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_, fun G hG => ?_, fun w hw => ?_⟩
  · rw [hct]; simp only [Matrix.mul_assoc, mcl' hu']; exact hu'
  · obtain ⟨hY, e1⟩ := ct_conj_form F h91 hC' hG
    set Y := gcomm C'ᴴ G
    have hYp := Wg_isPauli (LC_clifford F hC') hY
    obtain ⟨σ, hσ, -, f1⟩ := S1_Wg F h91 hC' hC' hY
    obtain ⟨t, ht, hsq⟩ := pauli_sq hYp
    refine ⟨σ * t, sign_mul hσ ht, ?_⟩
    rw [hct]
    calc C'ᴴ * C'ᴴ * G * (C' * C') = C'ᴴ * (C'ᴴ * G * C') * C' := by simp only [Matrix.mul_assoc]
      _ = C'ᴴ * (Y * G) * C' := by rw [e1]
      _ = (C'ᴴ * Y * C') * (C'ᴴ * G * C') := by simp only [Matrix.mul_assoc, mcl hu]
      _ = (σ * t) • G := by
          rw [f1, e1, Matrix.smul_mul, ← Matrix.mul_assoc Y Y G, hsq, Matrix.smul_mul, Matrix.one_mul,
            smul_smul]
  · obtain ⟨σ, hσ, a1, a2⟩ := S1_ct F h91 hC' hw
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    show C'ᴴ * C'ᴴ * w = w * (C'ᴴ * C'ᴴ)
    have hconj : C'ᴴ * C'ᴴ * w * (C' * C') = w := by
      calc C'ᴴ * C'ᴴ * w * (C' * C') = C'ᴴ * (C'ᴴ * w * C') * C' := by simp only [Matrix.mul_assoc]
        _ = w := by rw [a2, Matrix.mul_smul, Matrix.smul_mul, a2, smul_smul, hσ2, one_smul]
    calc C'ᴴ * C'ᴴ * w = C'ᴴ * C'ᴴ * w * ((C' * C') * (C'ᴴ * C'ᴴ)) := by
          rw [show (C' * C') * (C'ᴴ * C'ᴴ) = 1 by simp only [Matrix.mul_assoc, mcl hu]; exact hu,
            Matrix.mul_one]
      _ = (C'ᴴ * C'ᴴ * w * (C' * C')) * (C'ᴴ * C'ᴴ) := by simp only [Matrix.mul_assoc]
      _ = w * (C'ᴴ * C'ᴴ) := by rw [hconj]

lemma good_dressing {D : Op n} (hD : D ∈ dressings F) : Good F D := by
  rcases hD with ⟨E, hE, U, hU, rfl⟩ | ⟨C', hC', rfl⟩
  · rcases hE with ⟨q, a, b, rfl⟩ | hE
    · rcases factor_cases F hU with hUp | ⟨hUc, hUnp⟩
      · exact good_pauli_pauli F h91 (isPauli_single q a b) hUp
      · exact good_pd F h91 ⟨q, a, b, U, ⟨hU, hUnp⟩, rfl⟩
    · rcases factor_cases F hU with hUp | ⟨hUc, hUnp⟩
      · exact good_hook_pauli F h91 hE hUp
      · exact good_hook_cliff F h91 hE ⟨hU, hUnp⟩
  · exact good_sq F h91 hC'


lemma unitary_dressing {D : Op n} (hD : D ∈ dressings F) : D * Dᴴ = 1 := (good_dressing F h91 hD).1

lemma conj_of_B1 {C D : Op n} (hC : C ∈ LC F) (hD : D ∈ dressings F) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * D * Cᴴ = σ • D ∧ Cᴴ * D * C = σ • D := by
  have hg := good_key F hC (good_dressing F h91 hD)
  have hDu := unitary_dressing F h91 hD
  have hDu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hDu
  have hU := clifford_unitary (LC_clifford F hC)
  have hU' : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
  have e : C * D * Cᴴ = gcomm C D * D := by
    simp only [gcomm, Matrix.mul_assoc, hDu', Matrix.mul_one]
  have hmain : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ C * D * Cᴴ = σ • D := by
    rcases hg with h | h
    · exact ⟨1, Or.inl rfl, by rw [e, h, Matrix.one_mul, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, h, neg_one_smul, Matrix.neg_mul, Matrix.one_mul]⟩
  obtain ⟨σ, hσ, h1⟩ := hmain
  refine ⟨σ, hσ, h1, ?_⟩
  have h2 := congrArg (fun X => Cᴴ * X * C) h1
  simp only [Matrix.mul_assoc, mcl' hU', hU', Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at h2
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Matrix.mul_assoc]
  calc Cᴴ * (D * C) = (σ * σ) • (Cᴴ * (D * C)) := by rw [hσ2, one_smul]
    _ = σ • D := by rw [← smul_smul, ← h2]

lemma comm_of_conj {C C' D : Op n} (hC : C ∈ LC F) (hC' : C' ∈ LC F) (hD : D ∈ dressings F) :
    Commute (gcomm C C') D := by
  obtain ⟨σ, hσ, a1, a2⟩ := conj_of_B1 F h91 hC hD
  obtain ⟨τ, hτ, b1, b2⟩ := conj_of_B1 F h91 hC' hD
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hU := clifford_unitary (LC_clifford F hC)
  have hU' := clifford_unitary (LC_clifford F hC')
  set K := gcomm C C' with hK
  have hKu : K * Kᴴ = 1 := by
    rw [hK]
    simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hu1 : Cᴴ * C = 1 := mul_eq_one_comm.mp hU
    have hu2 : C'ᴴ * C' = 1 := mul_eq_one_comm.mp hU'
    simp only [mcl' hu1, mcl' hu2, mcl hU, mcl hU', hU, hU']
  have hKu' : Kᴴ * K = 1 := mul_eq_one_comm.mp hKu
  have hconj : K * D * Kᴴ = D := by
    rw [hK]
    calc gcomm C C' * D * (gcomm C C')ᴴ = C * (C' * (Cᴴ * (C'ᴴ * D * C') * C) * C'ᴴ) * Cᴴ := by
          simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (σ * τ * σ * τ) • D := by
          rw [b2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [a2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [b1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [a1]; simp only [smul_smul]
          congr 1 <;> ring
      _ = D := by
          rw [show σ * τ * σ * τ = (σ * σ) * (τ * τ) by ring, hσ2, hτ2, one_mul, one_smul]
  show K * D = D * K
  calc K * D = K * D * (Kᴴ * K) := by rw [hKu', Matrix.mul_one]
    _ = (K * D * Kᴴ) * K := by simp only [Matrix.mul_assoc]
    _ = D * K := by rw [hconj]

end Main

/-! ### Sign-normalizing unitaries are Paulis up to phase -/

lemma scalar_of_comm' {M : Op n} (hZ : ∀ q : Fin n, M * GoodQLTC.pauliZ (Pi.single q 1) =
      GoodQLTC.pauliZ (Pi.single q 1) * M)
    (hX : ∀ x : Fin n → ZMod 2, M * GoodQLTC.pauliX x = GoodQLTC.pauliX x * M) :
    M = M 0 0 • (1 : Op n) := by
  have hoff : ∀ b' b : Fin n → ZMod 2, b' ≠ b → M b' b = 0 := by
    intro b' b hne
    obtain ⟨q, hq⟩ : ∃ q, b' q ≠ b q := by
      by_contra hcon; push Not at hcon; exact hne (funext hcon)
    have hc := congrFun (congrFun (hZ q) b') b
    rw [pZ_eq, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    have e1 : (Pi.single q (1 : ZMod 2)) ⬝ᵥ b = b q := by simp [dotProduct, Pi.single_apply]
    have e2 : (Pi.single q (1 : ZMod 2)) ⬝ᵥ b' = b' q := by simp [dotProduct, Pi.single_apply]
    rw [e1, e2] at hc
    have hsg : sg (b q) ≠ sg (b' q) := by
      rcases zmod2_cases (b q) with h1 | h1 <;> rcases zmod2_cases (b' q) with h2 | h2
      · exact absurd (h2.trans h1.symm) hq
      · rw [h1, h2, sg_zero, sg_one]; norm_num
      · rw [h1, h2, sg_zero, sg_one]; norm_num
      · exact absurd (h2.trans h1.symm) hq
    have : M b' b * (sg (b q) - sg (b' q)) = 0 := by rw [mul_sub, hc]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hsg
  have hdiag : ∀ b : Fin n → ZMod 2, M b b = M 0 0 := by
    intro b
    have hc := congrFun (congrFun (hX b) b) 0
    simp only [GoodQLTC.pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul] at hc
    rw [Finset.sum_ite_eq' Finset.univ] at hc
    simp only [Finset.mem_univ, if_true, zero_add] at hc
    rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg (fun hb => hj (by
      have := congrArg (· + b) hb
      simp only [add_assoc, add_self_fn, add_zero] at this
      exact this.symm))) (by simp)] at hc
    simp only [zero_add, if_true] at hc
    exact hc
  ext b' b
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hb : b' = b
  · subst hb; rw [if_pos rfl, mul_one, hdiag]
  · rw [if_neg hb, mul_zero, hoff b' b hb]

lemma comm_of_conj_eq {N A : Op n} (hN : N * Nᴴ = 1) (h : N * A * Nᴴ = A) : N * A = A * N := by
  have hN' : Nᴴ * N = 1 := mul_eq_one_comm.mp hN
  calc N * A = N * A * (Nᴴ * N) := by rw [hN', Matrix.mul_one]
    _ = (N * A * Nᴴ) * N := by simp only [Matrix.mul_assoc]
    _ = A * N := by rw [h]

lemma pauliXZ_single_X (a b : Fin n → ZMod 2) (q : Fin n) :
    pauliXZ a b * GoodQLTC.pauliX (Pi.single q 1) =
      sg (b q) • (GoodQLTC.pauliX (Pi.single q 1) * pauliXZ a b) := by
  have h1 : GoodQLTC.pauliX (Pi.single q 1) = pauliXZ (Pi.single q 1) 0 := by
    simp [pauliXZ, pZ_zero]
  rw [h1, pXZ_mul, pXZ_mul]
  have e1 : b ⬝ᵥ (Pi.single q (1 : ZMod 2)) = b q := by simp [dotProduct, Pi.single_apply]
  rw [e1, zero_dotProduct, sg_zero, one_smul, add_comm (Pi.single q 1) a, zero_add, add_zero]

lemma pauliXZ_single_Z (a b : Fin n → ZMod 2) (q : Fin n) :
    GoodQLTC.pauliZ (Pi.single q 1) * pauliXZ a b =
      sg (a q) • (pauliXZ a b * GoodQLTC.pauliZ (Pi.single q 1)) := by
  have h1 : GoodQLTC.pauliZ (Pi.single q 1) = pauliXZ 0 (Pi.single q 1) := by
    simp [pauliXZ, pX_zero]
  rw [h1, pXZ_mul, pXZ_mul]
  have e1 : (Pi.single q (1 : ZMod 2)) ⬝ᵥ a = a q := by simp [dotProduct, Pi.single_apply]
  rw [e1, dotProduct_zero, sg_zero, one_smul, zero_add, add_zero, add_comm (Pi.single q 1) b]

lemma signchoice (s : ℂ) (hs : s = 1 ∨ s = -1) : ∃ a : ZMod 2, sg a = s := by
  rcases hs with rfl | rfl
  · exact ⟨0, sg_zero⟩
  · exact ⟨1, sg_one⟩

lemma pauli_of_signnorm {M : Op n} (hM : M * Mᴴ = 1)
    (h : ∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ M * G * Mᴴ = s • G) : IsPauliUpToPhase M := by
  have hM' : Mᴴ * M = 1 := mul_eq_one_comm.mp hM
  have hX : ∀ q : Fin n, ∃ b : ZMod 2, M * GoodQLTC.pauliX (Pi.single q 1) * Mᴴ =
      sg b • GoodQLTC.pauliX (Pi.single q 1) := by
    intro q
    obtain ⟨s, hs, e⟩ := h _ (isPauli_pX (Pi.single q 1))
    obtain ⟨b, rfl⟩ := signchoice s hs
    exact ⟨b, e⟩
  have hZ : ∀ q : Fin n, ∃ a : ZMod 2, M * GoodQLTC.pauliZ (Pi.single q 1) * Mᴴ =
      sg a • GoodQLTC.pauliZ (Pi.single q 1) := by
    intro q
    obtain ⟨s, hs, e⟩ := h _ (isPauli_pZ (Pi.single q 1))
    obtain ⟨a, rfl⟩ := signchoice s hs
    exact ⟨a, e⟩
  choose b hb using hX
  choose a ha using hZ
  set P := pauliXZ a b with hP
  have hPu : P * Pᴴ = 1 := pXZ_mul_ct a b
  have hPu' : Pᴴ * P = 1 := mul_eq_one_comm.mp hPu
  set N := Pᴴ * M with hN
  have hNu : N * Nᴴ = 1 := by
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, mcl hM]; exact hPu'
  have hsgsq : ∀ c : ZMod 2, sg c * sg c = 1 := by
    intro c; rcases sg_cases c with h | h <;> rw [h] <;> norm_num
  -- `Pᴴ X_q P = sg (b q) X_q`
  have hPX : ∀ q, Pᴴ * GoodQLTC.pauliX (Pi.single q 1) * P = sg (b q) • GoodQLTC.pauliX (Pi.single q 1) := by
    intro q
    have e := pauliXZ_single_X a b q
    rw [← hP] at e
    have e2 := congrArg (fun A => Pᴴ * A) e
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hPu', Matrix.one_mul] at e2
    -- e2 : X = sg (b q) • (Pᴴ * X * P)
    conv_rhs => rw [e2]
    rw [smul_smul, hsgsq, one_smul]
  have hPZ : ∀ q, Pᴴ * GoodQLTC.pauliZ (Pi.single q 1) * P = sg (a q) • GoodQLTC.pauliZ (Pi.single q 1) := by
    intro q
    have e := pauliXZ_single_Z a b q
    rw [← hP] at e
    have e2 := congrArg (fun A => Pᴴ * A) e
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hPu', Matrix.one_mul] at e2
    -- e2 : Pᴴ * Z * P = sg (a q) • Z
    exact e2
  have hNX : ∀ q, N * GoodQLTC.pauliX (Pi.single q 1) = GoodQLTC.pauliX (Pi.single q 1) * N := by
    intro q
    apply comm_of_conj_eq hNu
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Pᴴ * M * GoodQLTC.pauliX (Pi.single q 1) * (Mᴴ * P)
        = Pᴴ * (M * GoodQLTC.pauliX (Pi.single q 1) * Mᴴ) * P := by simp only [Matrix.mul_assoc]
      _ = GoodQLTC.pauliX (Pi.single q 1) := by
          rw [hb q, Matrix.mul_smul, Matrix.smul_mul, hPX q, smul_smul, hsgsq, one_smul]
  have hNZ : ∀ q, N * GoodQLTC.pauliZ (Pi.single q 1) = GoodQLTC.pauliZ (Pi.single q 1) * N := by
    intro q
    apply comm_of_conj_eq hNu
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Pᴴ * M * GoodQLTC.pauliZ (Pi.single q 1) * (Mᴴ * P)
        = Pᴴ * (M * GoodQLTC.pauliZ (Pi.single q 1) * Mᴴ) * P := by simp only [Matrix.mul_assoc]
      _ = GoodQLTC.pauliZ (Pi.single q 1) := by
          rw [ha q, Matrix.mul_smul, Matrix.smul_mul, hPZ q, smul_smul, hsgsq, one_smul]
  have hNXall : ∀ x : Fin n → ZMod 2, N * GoodQLTC.pauliX x = GoodQLTC.pauliX x * N := by
    intro x
    have hx : GoodQLTC.pauliX x = ((List.ofFn (fun q => Pi.single q (x q))).map GoodQLTC.pauliX).prod := by
      rw [pX_list, List.sum_ofFn, Finset.univ_sum_single]
    rw [hx]
    apply Commute.list_prod_right
    intro Y hY
    rw [List.mem_map] at hY
    obtain ⟨v, hv, rfl⟩ := hY
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hv
    rcases zmod2_cases (x q) with h0 | h1
    · rw [h0, Pi.single_zero, pX_zero]; exact Commute.one_right N
    · rw [h1]; exact hNX q
  have hNs := scalar_of_comm' hNZ hNXall
  set c := N 0 0 with hc
  have hMeq : M = c • P := by
    calc M = P * N := by rw [hN, ← Matrix.mul_assoc, hPu, Matrix.one_mul]
      _ = c • P := by rw [hNs, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, a, b, ?_, hMeq⟩
  have h1 : M * Mᴴ = (c * star c) • (1 : Op n) := by
    rw [hMeq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPu]
  rw [hM] at h1
  have h2 := scalar_eq (a := 1) (b := c * star c) (by rw [one_smul]; exact h1)
  have h3 : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, ← h2]
  have h4 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h3
  have h5 : 0 ≤ ‖c‖ := norm_nonneg c
  nlinarith [h4, h5]


/-! ### Products of factors -/

section L2

variable (F : FactoredGens n)

/-- Signed products of Pauli dressings. -/
def WA (X : Op n) : Prop :=
  ∃ (s : ℂ) (L : List (Op n)), (s = 1 ∨ s = -1) ∧ (∀ y ∈ L, y ∈ pauliDressings F) ∧ X = s • L.prod

lemma WA_one : WA F 1 := ⟨1, [], Or.inl rfl, by simp, by simp⟩

lemma WA_mul {X Y : Op n} (hX : WA F X) (hY : WA F Y) {u : ℂ} (hu : u = 1 ∨ u = -1) :
    WA F (u • X * Y) := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  obtain ⟨t, M, ht, hM, rfl⟩ := hY
  refine ⟨u * s * t, L ++ M, sign_mul (sign_mul hu hs) ht, ?_, ?_⟩
  · intro Z hZ
    rcases List.mem_append.1 hZ with h | h
    · exact hL Z h
    · exact hM Z h
  · rw [List.prod_append, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma WA_of_Wg {C X : Op n} (hC : C ∈ LC F) (hX : Wg C X) : WA F X := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  refine ⟨s, L, hs, fun y hy => ?_, rfl⟩
  obtain ⟨q, a, b, rfl⟩ := hL y hy
  exact ⟨q, a, b, C, hC, rfl⟩

lemma WA_isPauli {X : Op n} (hX : WA F X) : IsPauli X := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  apply isPauli_sign _ hs
  induction L with
  | nil => exact isPauli_one
  | cons Y L ih =>
    rw [List.prod_cons]
    exact isPauli_mul (pd_isPauli F (hL Y List.mem_cons_self))
      (ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)))

lemma factor_unitary {U : Op n} (hU : U ∈ factorSet F) : U * Uᴴ = 1 := by
  rcases factor_cases F hU with h | h
  · exact pauli_mul_ct h
  · exact clifford_unitary h.1

/-- `V` fixes `X` up to a sign, in both directions. -/
def Fix (V X : Op n) : Prop := ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ V * X * Vᴴ = σ • X ∧ Vᴴ * X * V = σ • X

lemma fix_of_one_side {V X : Op n} (hV : V * Vᴴ = 1) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (h : V * X * Vᴴ = σ • X) : Fix V X := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  refine ⟨σ, hσ, h, ?_⟩
  have h2 := congrArg (fun A => Vᴴ * A * V) h
  simp only [Matrix.mul_assoc, mcl' hV', hV', Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at h2
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Matrix.mul_assoc]
  calc Vᴴ * (X * V) = (σ * σ) • (Vᴴ * (X * V)) := by rw [hσ2, one_smul]
    _ = σ • X := by rw [← smul_smul, ← h2]

lemma fix_pauli_pauli {V X : Op n} (hV : IsPauli V) (hX : IsPauli X) : Fix V X := by
  obtain ⟨u, hu, h⟩ := pauli_conj hV hX
  exact fix_of_one_side (pauli_mul_ct hV) hu h

lemma fix_mul {V X Y : Op n} (hV : V * Vᴴ = 1) (hX : Fix V X) (hY : Fix V Y) : Fix V (X * Y) := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  obtain ⟨σ, hσ, a1, a2⟩ := hX
  obtain ⟨τ, hτ, b1, b2⟩ := hY
  refine ⟨σ * τ, sign_mul hσ hτ, ?_, ?_⟩
  · calc V * (X * Y) * Vᴴ = (V * X * Vᴴ) * (V * Y * Vᴴ) := by simp only [Matrix.mul_assoc, mcl' hV']
      _ = (σ * τ) • (X * Y) := by rw [a1, b1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · calc Vᴴ * (X * Y) * V = (Vᴴ * X * V) * (Vᴴ * Y * V) := by simp only [Matrix.mul_assoc, mcl hV]
      _ = (σ * τ) • (X * Y) := by rw [a2, b2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma fix_smul {V X : Op n} (hV : V * Vᴴ = 1) (hX : Fix V X) (c : ℂ) : Fix V (c • X) := by
  obtain ⟨σ, hσ, a1, a2⟩ := hX
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, a1, smul_comm]
  · rw [Matrix.mul_smul, Matrix.smul_mul, a2, smul_comm]

lemma fix_one {V : Op n} (hV : V * Vᴴ = 1) : Fix V 1 :=
  ⟨1, Or.inl rfl, by rw [Matrix.mul_one, hV, one_smul], by
    rw [Matrix.mul_one, mul_eq_one_comm.mp hV, one_smul]⟩

lemma fix_WA {V X : Op n} (hV : V * Vᴴ = 1) (hfix : ∀ y ∈ pauliDressings F, Fix V y) (hX : WA F X) :
    Fix V X := by
  obtain ⟨s, L, hs, hL, rfl⟩ := hX
  apply fix_smul hV _ s
  induction L with
  | nil => exact fix_one hV
  | cons Y L ih =>
    rw [List.prod_cons]
    exact fix_mul hV (hfix Y (hL Y List.mem_cons_self))
      (ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)))

/-- Fixing is inherited by products of unitaries. -/
lemma fix_prod (L : List (Op n)) (hu : ∀ U ∈ L, U * Uᴴ = 1) {X : Op n} (hX : ∀ U ∈ L, Fix U X) :
    Fix L.prod X ∧ L.prod * L.prodᴴ = 1 := by
  induction L with
  | nil => exact ⟨⟨1, Or.inl rfl, by simp, by simp⟩, by simp⟩
  | cons U L ih =>
    obtain ⟨⟨σ, hσ, a1, a2⟩, hLu⟩ := ih (fun V hV => hu V (List.mem_cons_of_mem _ hV))
      (fun V hV => hX V (List.mem_cons_of_mem _ hV))
    obtain ⟨τ, hτ, b1, b2⟩ := hX U List.mem_cons_self
    have hUu := hu U List.mem_cons_self
    have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
    rw [List.prod_cons]
    refine ⟨⟨σ * τ, sign_mul hσ hτ, ?_, ?_⟩, ?_⟩
    · calc U * L.prod * X * (U * L.prod)ᴴ = U * (L.prod * X * L.prodᴴ) * Uᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (σ * τ) • X := by rw [a1, Matrix.mul_smul, Matrix.smul_mul, b1, smul_smul]
    · calc (U * L.prod)ᴴ * X * (U * L.prod) = L.prodᴴ * (Uᴴ * X * U) * L.prod := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (σ * τ) • X := by rw [b2, Matrix.mul_smul, Matrix.smul_mul, a2, smul_smul, mul_comm]
    · rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc, mcl hLu]
      exact hUu

lemma gcomm_comm_of_fix {E U X : Op n} (hEu : E * Eᴴ = 1) (hUu : U * Uᴴ = 1)
    (hE : Fix E X) (hU : Fix U X) : Commute (gcomm E U) X := by
  obtain ⟨σE, hσE, a1, a2⟩ := hE
  obtain ⟨σU, hσU, b1, b2⟩ := hU
  have hσE2 : σE * σE = 1 := by rcases hσE with rfl | rfl <;> norm_num
  have hσU2 : σU * σU = 1 := by rcases hσU with rfl | rfl <;> norm_num
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
  have hDct : (gcomm E U)ᴴ = U * E * Uᴴ * Eᴴ := by
    simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hconj : gcomm E U * X * (gcomm E U)ᴴ = X := by
    rw [hDct]
    calc gcomm E U * X * (U * E * Uᴴ * Eᴴ) = E * (U * (Eᴴ * (Uᴴ * X * U) * E) * Uᴴ) * Eᴴ := by
          simp only [gcomm, Matrix.mul_assoc]
      _ = (σE * σU * σE * σU) • X := by
          rw [b2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [a2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [b1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [a1]; simp only [smul_smul]
          congr 1 <;> ring
      _ = X := by
          rw [show σE * σU * σE * σU = (σE * σE) * (σU * σU) by ring, hσE2, hσU2, one_mul, one_smul]
  have hDu : gcomm E U * (gcomm E U)ᴴ = 1 := by
    rw [hDct]; simp only [gcomm, Matrix.mul_assoc, mcl' hUu', mcl' hEu', mcl hUu, mcl hEu, hEu, hUu]
  have hDu' : (gcomm E U)ᴴ * gcomm E U = 1 := mul_eq_one_comm.mp hDu
  show gcomm E U * X = X * gcomm E U
  calc gcomm E U * X = gcomm E U * X * ((gcomm E U)ᴴ * gcomm E U) := by rw [hDu', Matrix.mul_one]
    _ = (gcomm E U * X * (gcomm E U)ᴴ) * gcomm E U := by simp only [Matrix.mul_assoc]
    _ = X * gcomm E U := by rw [hconj]

lemma gcomm_unitary {E U : Op n} (hEu : E * Eᴴ = 1) (hUu : U * Uᴴ = 1) :
    gcomm E U * (gcomm E U)ᴴ = 1 := by
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
  simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    mcl' hUu', mcl' hEu', mcl hUu, mcl hEu, hEu, hUu]

lemma pauli_fix_of_signnorm {U X : Op n} (hU : IsPauli U) (hXu : X * Xᴴ = 1)
    (hX : ∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ X * G * Xᴴ = s • G) : Fix U X := by
  obtain ⟨s, hs, e⟩ := hX U hU
  have hXu' : Xᴴ * X = 1 := mul_eq_one_comm.mp hXu
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e1 : X * U = s • (U * X) := by
    calc X * U = X * U * (Xᴴ * X) := by rw [hXu', Matrix.mul_one]
      _ = (X * U * Xᴴ) * X := by simp only [Matrix.mul_assoc]
      _ = s • (U * X) := by rw [e, Matrix.smul_mul]
  have e2 : U * X = s • (X * U) := by rw [e1, smul_smul, hss, one_smul]
  apply fix_of_one_side (pauli_mul_ct hU) hs
  rw [e2, Matrix.smul_mul, Matrix.mul_assoc, pauli_mul_ct hU, Matrix.mul_one]

lemma fix_of_gcomm {U X : Op n} (hXu : X * Xᴴ = 1) (hUu : U * Uᴴ = 1)
    (h : gcomm U X = 1 ∨ gcomm U X = -1) : Fix U X := by
  have hXu' : Xᴴ * X = 1 := mul_eq_one_comm.mp hXu
  have e : U * X * Uᴴ = gcomm U X * X := by
    simp only [gcomm, Matrix.mul_assoc, hXu', Matrix.mul_one]
  rcases h with h | h
  · exact fix_of_one_side hUu (Or.inl rfl) (by rw [e, h, Matrix.one_mul, one_smul])
  · exact fix_of_one_side hUu (Or.inr rfl) (by rw [e, h, neg_one_smul, Matrix.neg_mul, Matrix.one_mul])

variable (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D')
include h91

lemma factor_fix_pd {U y : Op n} (hU : U ∈ factorSet F) (hy : y ∈ pauliDressings F) : Fix U y := by
  rcases factor_cases F hU with h | h
  · exact fix_pauli_pauli h (pd_isPauli F hy)
  · obtain ⟨σ, hσ, a1, a2⟩ := S1_ct F h91 ⟨hU, h.2⟩ hy
    exact ⟨σ, hσ, a1, a2⟩

lemma factor_fix_WA {U X : Op n} (hU : U ∈ factorSet F) (hX : WA F X) : Fix U X :=
  fix_WA F (factor_unitary F hU) (fun y hy => factor_fix_pd F h91 hU hy) hX

lemma factor_conj {U G : Op n} (hU : U ∈ factorSet F) (hG : IsPauli G) :
    ∃ Y, WA F Y ∧ Uᴴ * G * U = Y * G := by
  rcases factor_cases F hU with h | h
  · obtain ⟨u, hu, e⟩ := pauli_conj (isPauli_ct h) hG
    rw [Matrix.conjTranspose_conjTranspose] at e
    refine ⟨u • 1, ⟨u, [], hu, by simp, by simp⟩, ?_⟩
    rw [e, Matrix.smul_mul, Matrix.one_mul]
  · obtain ⟨hW, e⟩ := ct_conj_form F h91 (V := U) ⟨hU, h.2⟩ hG
    exact ⟨_, WA_of_Wg F ⟨hU, h.2⟩ hW, e⟩

/-- Products of factors: conjugation of Paulis by `WA` elements. -/
lemma prod_conj (L : List (Op n)) (hL : ∀ U ∈ L, U ∈ factorSet F) {G : Op n} (hG : IsPauli G) :
    ∃ Y, WA F Y ∧ L.prodᴴ * G * L.prod = Y * G := by
  induction L with
  | nil => exact ⟨1, WA_one F, by simp⟩
  | cons U L ih =>
    obtain ⟨Y', hY', e'⟩ := ih (fun V hV => hL V (List.mem_cons_of_mem _ hV))
    have hUf := hL U List.mem_cons_self
    obtain ⟨YU, hYU, eU⟩ := factor_conj F h91 hUf hG
    have hLu := (fix_prod L (fun V hV => factor_unitary F (hL V (List.mem_cons_of_mem _ hV)))
      (X := 1) (fun V hV => fix_one (factor_unitary F (hL V (List.mem_cons_of_mem _ hV))))).2
    obtain ⟨σ, hσ, -, f2⟩ := (fix_prod L (fun V hV => factor_unitary F (hL V (List.mem_cons_of_mem _ hV)))
      (X := YU) (fun V hV => factor_fix_WA F h91 (hL V (List.mem_cons_of_mem _ hV)) hYU)).1
    refine ⟨σ • YU * Y', WA_mul F hYU hY' hσ, ?_⟩
    rw [List.prod_cons, Matrix.conjTranspose_mul]
    calc L.prodᴴ * Uᴴ * G * (U * L.prod) = L.prodᴴ * (Uᴴ * G * U) * L.prod := by
          simp only [Matrix.mul_assoc]
      _ = (L.prodᴴ * YU * L.prod) * (L.prodᴴ * G * L.prod) := by
          rw [eU]; simp only [Matrix.mul_assoc, mcl hLu]
      _ = σ • YU * Y' * G := by
          rw [f2, e', Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]

lemma signnorm_gcomm {E U : Op n} (hEu : E * Eᴴ = 1) (hUu : U * Uᴴ = 1)
    (hEc : ∀ G, IsPauli G → ∃ Y, WA F Y ∧ Eᴴ * G * E = Y * G)
    (hUc : ∀ G, IsPauli G → ∃ Y, WA F Y ∧ Uᴴ * G * U = Y * G)
    (hEf : ∀ X, WA F X → Fix E X) (hUf : ∀ X, WA F X → Fix U X) :
    ∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ gcomm E U * G * (gcomm E U)ᴴ = s • G := by
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
  have hDct : (gcomm E U)ᴴ = U * E * Uᴴ * Eᴴ := by
    simp only [gcomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  intro G hG
  obtain ⟨Y₁, hY₁, e1⟩ := hUc G hG
  obtain ⟨Y₂, hY₂, e2⟩ := hEc G hG
  have hY₁p := WA_isPauli F hY₁
  have hY₂p := WA_isPauli F hY₂
  obtain ⟨σ₁, hσ₁, -, f1⟩ := hEf Y₁ hY₁
  obtain ⟨σ₂, hσ₂, f2, -⟩ := hUf Y₁ hY₁
  obtain ⟨σ₃, hσ₃, f3, -⟩ := hUf Y₂ hY₂
  obtain ⟨σ₄, hσ₄, f4, -⟩ := hEf Y₂ hY₂
  obtain ⟨u, hu, f5⟩ := pauli_conj hY₁p hY₂p
  have g1 := conj_form F h91 hUu hUu' hY₁p e1 hσ₂ f2
  have g2 := conj_form F h91 hEu hEu' hY₂p e2 hσ₄ f4
  have hσ2 : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ4 : σ₄ * σ₄ = 1 := by rcases hσ₄ with rfl | rfl <;> norm_num
  refine ⟨σ₁ * σ₃ * u, sign_mul (sign_mul hσ₁ hσ₃) hu, ?_⟩
  have step1 : Eᴴ * (Uᴴ * G * U) * E = σ₁ • (Y₁ * (Y₂ * G)) := by
    rw [e1]
    calc Eᴴ * (Y₁ * G) * E = (Eᴴ * Y₁ * E) * (Eᴴ * G * E) := by
          simp only [Matrix.mul_assoc, mcl hEu]
      _ = σ₁ • (Y₁ * (Y₂ * G)) := by rw [f1, e2, Matrix.smul_mul]
  have step2 : U * (Y₁ * (Y₂ * G)) * Uᴴ = (σ₃ * u) • (Y₂ * G) := by
    calc U * (Y₁ * (Y₂ * G)) * Uᴴ = (U * Y₁ * Uᴴ) * ((U * Y₂ * Uᴴ) * (U * G * Uᴴ)) := by
          simp only [Matrix.mul_assoc, mcl' hUu']
      _ = (σ₂ * σ₃ * σ₂) • (Y₁ * Y₂ * Y₁ᴴ * G) := by
          rw [f2, f3, g1]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (σ₃ * u) • (Y₂ * G) := by
          rw [f5, Matrix.smul_mul, smul_smul]
          congr 1
          linear_combination (σ₃ * u) * hσ2
  have step3 : E * (Y₂ * G) * Eᴴ = G := by
    calc E * (Y₂ * G) * Eᴴ = (E * Y₂ * Eᴴ) * (E * G * Eᴴ) := by
          simp only [Matrix.mul_assoc, mcl' hEu']
      _ = (σ₄ * σ₄) • (Y₂ * (Y₂ᴴ * G)) := by
          rw [f4, g2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = G := by rw [hσ4, one_smul, ← Matrix.mul_assoc, pauli_mul_ct hY₂p, Matrix.one_mul]
  rw [hDct]
  calc gcomm E U * G * (U * E * Uᴴ * Eᴴ)
      = E * (U * (Eᴴ * (Uᴴ * G * U) * E) * Uᴴ) * Eᴴ := by
        simp only [gcomm, Matrix.mul_assoc]
    _ = (σ₁ * σ₃ * u) • G := by
        rw [step1]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [step2]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [step3, smul_smul, mul_assoc]

lemma gen_props (j : Fin n) : F.gen j * (F.gen j)ᴴ = 1 ∧
    (∀ G, IsPauli G → ∃ Y, WA F Y ∧ (F.gen j)ᴴ * G * F.gen j = Y * G) ∧
    (∀ X, WA F X → Fix (F.gen j) X) := by
  have hL : ∀ U ∈ F.factors j, U ∈ factorSet F := fun U hU => ⟨j, hU⟩
  rw [F.gen_eq j]
  refine ⟨(fix_prod (F.factors j) (fun U hU => factor_unitary F (hL U hU)) (X := 1)
      (fun U hU => fix_one (factor_unitary F (hL U hU)))).2,
    fun G hG => prod_conj F h91 (F.factors j) hL hG,
    fun X hX => (fix_prod (F.factors j) (fun U hU => factor_unitary F (hL U hU))
      (fun U hU => factor_fix_WA F h91 (hL U hU) hX)).1⟩

lemma gen_fix {j : Fin n} {X : Op n} (hX : ∀ U ∈ factorSet F, Fix U X) : Fix (F.gen j) X := by
  have hL : ∀ U ∈ F.factors j, U ∈ factorSet F := fun U hU => ⟨j, hU⟩
  rw [F.gen_eq j]
  exact (fix_prod (F.factors j) (fun U hU => factor_unitary F (hL U hU))
    (fun U hU => hX U (hL U hU))).1

lemma B_signnorm (k l : Fin n) :
    ∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      gcomm (F.gen k) (F.gen l) * G * (gcomm (F.gen k) (F.gen l))ᴴ = s • G :=
  signnorm_gcomm F h91 (gen_props F h91 k).1 (gen_props F h91 l).1 (gen_props F h91 k).2.1
    (gen_props F h91 l).2.1 (gen_props F h91 k).2.2 (gen_props F h91 l).2.2

lemma B_good (k l : Fin n) : Good F (gcomm (F.gen k) (F.gen l)) := by
  refine ⟨gcomm_unitary (gen_props F h91 k).1 (gen_props F h91 l).1, B_signnorm F h91 k l,
    fun w hw => ?_⟩
  have hwA : WA F w := ⟨1, [w], Or.inl rfl, fun y hy => by rw [List.mem_singleton.1 hy]; exact hw,
    by simp⟩
  exact gcomm_comm_of_fix (gen_props F h91 k).1 (gen_props F h91 l).1
    ((gen_props F h91 k).2.2 w hwA) ((gen_props F h91 l).2.2 w hwA)

lemma factor_fix_B {U : Op n} (hU : U ∈ factorSet F) (k l : Fin n) :
    Fix U (gcomm (F.gen k) (F.gen l)) := by
  have hg := B_good F h91 k l
  rcases factor_cases F hU with h | h
  · exact pauli_fix_of_signnorm h hg.1 hg.2.1
  · exact fix_of_gcomm hg.1 (factor_unitary F hU) (good_key F ⟨hU, h.2⟩ hg)

lemma error_fix_B {E : Op n} (hE : E ∈ dataErrors F) (k l : Fin n) :
    Fix E (gcomm (F.gen k) (F.gen l)) := by
  rcases hE with ⟨q, a, b, rfl⟩ | hE
  · have hg := B_good F h91 k l
    exact pauli_fix_of_signnorm (isPauli_single q a b) hg.1 hg.2.1
  · exact factor_fix_B F h91 hE.1 k l

lemma factor_fix_dressing {U D : Op n} (hU : U ∈ factorSet F) (hD : D ∈ dressings F) : Fix U D := by
  have hg := good_dressing F h91 hD
  rcases factor_cases F hU with h | h
  · exact pauli_fix_of_signnorm h hg.1 hg.2.1
  · obtain ⟨σ, hσ, a1, a2⟩ := conj_of_B1 F h91 ⟨hU, h.2⟩ hD
    exact ⟨σ, hσ, a1, a2⟩

lemma B_comm_dressing {D : Op n} (hD : D ∈ dressings F) (k l : Fin n) :
    Commute (gcomm (F.gen k) (F.gen l)) D :=
  gcomm_comm_of_fix (gen_props F h91 k).1 (gen_props F h91 l).1
    (gen_fix F h91 (fun U hU => factor_fix_dressing F h91 hU hD))
    (gen_fix F h91 (fun U hU => factor_fix_dressing F h91 hU hD))

lemma mul_unitary {A B : Op n} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A * B) * (A * B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, mcl hB]
  exact hA

lemma list_conj : ∀ (m : ℕ) (d U : Fin m → Op n),
    (∀ i, d i * (d i)ᴴ = 1) → (∀ i, U i * (U i)ᴴ = 1) → ∀ X : Op n,
    (∀ i, d i * X = X * d i) → (∀ i, Fix (U i) X) →
    (List.ofFn (fun i => d i * U i)).prod * X * ((List.ofFn (fun i => d i * U i)).prod)ᴴ =
      (List.ofFn U).prod * X * ((List.ofFn U).prod)ᴴ ∧
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (List.ofFn U).prod * X * ((List.ofFn U).prod)ᴴ = σ • X := by
  intro m
  induction m with
  | zero =>
    intro d U _ _ X _ _
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      true_and]
    exact ⟨1, Or.inl rfl, by rw [one_smul]⟩
  | succ m ih =>
    intro d U hdu hUu X hXd hXU
    obtain ⟨h1, σ', hσ', h2⟩ := ih (fun i => d i.succ) (fun i => U i.succ) (fun i => hdu i.succ)
      (fun i => hUu i.succ) X (fun i => hXd i.succ) (fun i => hXU i.succ)
    obtain ⟨σ0, hσ0, a1, -⟩ := hXU 0
    have hd0 := hdu 0
    have hd0' : (d 0)ᴴ * d 0 = 1 := mul_eq_one_comm.mp hd0
    simp only [List.ofFn_succ, List.prod_cons]
    have eU : U 0 * (List.ofFn fun i => U i.succ).prod * X * (U 0 * (List.ofFn fun i => U i.succ).prod)ᴴ =
        (σ' * σ0) • X := by
      calc U 0 * (List.ofFn fun i => U i.succ).prod * X * (U 0 * (List.ofFn fun i => U i.succ).prod)ᴴ
          = U 0 * ((List.ofFn fun i => U i.succ).prod * X * ((List.ofFn fun i => U i.succ).prod)ᴴ) *
              (U 0)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (σ' * σ0) • X := by rw [h2, Matrix.mul_smul, Matrix.smul_mul, a1, smul_smul]
    refine ⟨?_, σ' * σ0, sign_mul hσ' hσ0, eU⟩
    rw [eU]
    have hdX : d 0 * X * (d 0)ᴴ = X := by
      rw [hXd 0, Matrix.mul_assoc, hd0, Matrix.mul_one]
    calc d 0 * U 0 * (List.ofFn fun i => d i.succ * U i.succ).prod * X *
          (d 0 * U 0 * (List.ofFn fun i => d i.succ * U i.succ).prod)ᴴ
        = d 0 * (U 0 * ((List.ofFn fun i => d i.succ * U i.succ).prod * X *
            ((List.ofFn fun i => d i.succ * U i.succ).prod)ᴴ) * (U 0)ᴴ) * (d 0)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (σ' * σ0) • X := by
          rw [h1, h2]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [a1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [hdX, smul_smul]

variable (ψ₀ : Vec n) (hS : StandingSetting F ψ₀)
include hS

omit h91 in
lemma psi0_ne : ψ₀ ≠ 0 := by
  intro h0
  have := hS.2.2.2.1
  rw [h0] at this
  simp [IsUnitVec, sqNorm] at this

omit h91 in
lemma gen_ct_psi0 (j : Fin n) : (F.gen j)ᴴ *ᵥ ψ₀ = ψ₀ := by
  rw [hS.1 j]; exact hS.2.2.2.2 j

omit h91 in
lemma B_psi0 (k l : Fin n) : gcomm (F.gen k) (F.gen l) *ᵥ ψ₀ = ψ₀ := by
  simp only [gcomm, ← Matrix.mulVec_mulVec, gen_ct_psi0 F ψ₀ hS, hS.2.2.2.2]

lemma gen_B (j k l : Fin n) :
    F.gen j * gcomm (F.gen k) (F.gen l) * (F.gen j)ᴴ = gcomm (F.gen k) (F.gen l) := by
  obtain ⟨σ, hσ, a1, -⟩ := gen_fix F h91 (j := j) (fun U hU => factor_fix_B F h91 hU k l)
  have hv : (F.gen j * gcomm (F.gen k) (F.gen l) * (F.gen j)ᴴ) *ᵥ ψ₀ = ψ₀ := by
    simp only [← Matrix.mulVec_mulVec, gen_ct_psi0 F ψ₀ hS, B_psi0 F ψ₀ hS, hS.2.2.2.2]
  rw [a1, Matrix.smul_mulVec, B_psi0 F ψ₀ hS] at hv
  rcases hσ with h | h
  · rw [a1, h, one_smul]
  · exfalso
    rw [h, neg_one_smul] at hv
    apply psi0_ne F ψ₀ hS
    have : (2 : ℂ) • ψ₀ = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hv]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma M_comm_B {M : Op n} (hM : M ∈ effMeasured F) (k l : Fin n) :
    M * gcomm (F.gen k) (F.gen l) = gcomm (F.gen k) (F.gen l) * M := by
  obtain ⟨j, d, hd, rfl⟩ := hM
  set B := gcomm (F.gen k) (F.gen l) with hB
  have hdu : ∀ i, d i * (d i)ᴴ = 1 := by
    intro i
    rcases hd i with h | h
    · rw [h, Matrix.conjTranspose_one, Matrix.mul_one]
    · exact (good_dressing F h91 h).1
  have hUf : ∀ i, (F.factors j).get i ∈ factorSet F := fun i => ⟨j, List.get_mem _ _⟩
  have hdB : ∀ i, d i * B = B * d i := by
    intro i
    rcases hd i with h | h
    · rw [h, Matrix.one_mul, Matrix.mul_one]
    · exact ((B_comm_dressing F h91 h k l).eq).symm
  obtain ⟨h1, -⟩ := list_conj F h91 (F.factors j).length d (fun i => (F.factors j).get i) hdu
    (fun i => factor_unitary F (hUf i)) B hdB (fun i => factor_fix_B F h91 (hUf i) k l)
  rw [List.ofFn_get, ← F.gen_eq j, gen_B F h91 ψ₀ hS] at h1
  -- h1 : M * B * Mᴴ = B
  set M := (List.ofFn fun i => d i * (F.factors j).get i).prod with hMdef
  have hMu : M * Mᴴ = 1 := by
    rw [hMdef]
    apply (fix_prod _ (fun V hV => ?_) (X := 1) (fun V hV => fix_one ?_)).2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hV
      exact mul_unitary F h91 (hdu i) (factor_unitary F (hUf i))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hV
      exact mul_unitary F h91 (hdu i) (factor_unitary F (hUf i))
  have hMu' : Mᴴ * M = 1 := mul_eq_one_comm.mp hMu
  calc M * B = M * B * (Mᴴ * M) := by rw [hMu', Matrix.mul_one]
    _ = (M * B * Mᴴ) * M := by simp only [Matrix.mul_assoc]
    _ = B * M := by rw [h1]

lemma inv_reach {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) :
    ∀ k l : Fin n, gcomm (F.gen k) (F.gen l) *ᵥ ψ = ψ ∨ gcomm (F.gen k) (F.gen l) *ᵥ ψ = -ψ := by
  induction hR with
  | init => intro k l; left; exact B_psi0 F ψ₀ hS k l
  | @error ψ G E _ hE ih =>
    intro k l
    obtain ⟨σ, hσ, -, a2⟩ := error_fix_B F h91 hE k l
    have hEu : E * Eᴴ = 1 := by
      rcases hE with ⟨q, a, b, rfl⟩ | hE
      · exact pauli_mul_ct (isPauli_single q a b)
      · exact factor_unitary F hE.1
    have key : gcomm (F.gen k) (F.gen l) *ᵥ (E *ᵥ ψ) = σ • (E *ᵥ (gcomm (F.gen k) (F.gen l) *ᵥ ψ)) := by
      have : gcomm (F.gen k) (F.gen l) * E = E * (σ • gcomm (F.gen k) (F.gen l)) := by
        rw [← a2]; simp only [Matrix.mul_assoc, mcl hEu]
      rw [Matrix.mulVec_mulVec, this, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [key]
    rcases ih k l with h | h <;> rcases hσ with rfl | rfl
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
    · right; rw [h, Matrix.mulVec_neg, one_smul]
    · left; rw [h, Matrix.mulVec_neg, neg_one_smul, neg_neg]
  | @measRandom ψ G M p b _ hM _ _ _ ih =>
    intro k l
    have hc := M_comm_B F h91 ψ₀ hS hM k l
    have hP : gcomm (F.gen k) (F.gen l) * proj b M = proj b M * gcomm (F.gen k) (F.gen l) := by
      simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, hc]
    simp only [postState, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP]
    rw [← Matrix.mulVec_mulVec]
    rcases ih k l with h | h
    · left; rw [h]
    · right; rw [h, Matrix.mulVec_neg, smul_neg]
  | @measOther ψ G M b _ hM _ _ _ ih =>
    intro k l
    have hc := M_comm_B F h91 ψ₀ hS hM k l
    have hP : gcomm (F.gen k) (F.gen l) * proj b M = proj b M * gcomm (F.gen k) (F.gen l) := by
      simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, hc]
    simp only [postState, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP]
    rw [← Matrix.mulVec_mulVec]
    rcases ih k l with h | h
    · left; rw [h]
    · right; rw [h, Matrix.mulVec_neg, smul_neg]

omit hS in
lemma acc_props (i k l : Fin n) {D : Op n} (hD : D ∈ accDressings F) :
    D * Dᴴ = 1 ∧ Fix (F.gen i) D ∧ Commute (gcomm (F.gen k) (F.gen l)) D := by
  have hGu := (gen_props F h91 i).1
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m, rfl⟩
    · exact ⟨(good_dressing F h91 hx).1, gen_fix F h91 (fun U hU => factor_fix_dressing F h91 hU hx),
        B_comm_dressing F h91 hx k l⟩
    · refine ⟨?_, fix_smul hGu (fix_one hGu) _, (Commute.one_right _).smul_right _⟩
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, mul_comm, I_pow_star_mul, one_smul]
  | one => exact ⟨by simp, fix_one hGu, Commute.one_right _⟩
  | mul x y _ _ hx hy =>
    exact ⟨mul_unitary F h91 hx.1 hy.1, fix_mul hGu hx.2.1 hy.2.1, hx.2.2.mul_right hy.2.2⟩


/-! ### Dressed words -/

omit hS in
lemma factor_fix_acc {U D : Op n} (hU : U ∈ factorSet F) (hD : D ∈ accDressings F) : Fix U D := by
  have hUu := factor_unitary F hU
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m, rfl⟩
    · exact factor_fix_dressing F h91 hU hx
    · exact fix_smul hUu (fix_one hUu) _
  | one => exact fix_one hUu
  | mul x y _ _ hx hy => exact fix_mul hUu hx hy

omit hS in
lemma acc_unitary {D : Op n} (hD : D ∈ accDressings F) : D * Dᴴ = 1 := by
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m, rfl⟩
    · exact (good_dressing F h91 hx).1
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, mul_comm, I_pow_star_mul, one_smul]
  | one => simp
  | mul x y _ _ hx hy => exact mul_unitary F h91 hx hy

omit hS in
lemma acc_signnorm {D : Op n} (hD : D ∈ accDressings F) :
    ∀ G, IsPauli G → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * G * Dᴴ = s • G := by
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m, rfl⟩
    · exact (good_dressing F h91 hx).2.1
    · intro G _
      refine ⟨1, Or.inl rfl, ?_⟩
      have hI : star (Complex.I ^ m) * Complex.I ^ m = 1 := I_pow_star_mul m
      have hI' : Complex.I ^ m * star (Complex.I ^ m) = 1 := by rw [mul_comm]; exact hI
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hI, hI',
        one_smul]
  | one => intro G _; exact ⟨1, Or.inl rfl, by simp⟩
  | mul x y hx' hy' hx hy =>
    intro G hG
    obtain ⟨t, ht, e2⟩ := hy G hG
    obtain ⟨s, hs, e1⟩ := hx G hG
    refine ⟨s * t, sign_mul hs ht, ?_⟩
    rw [Matrix.conjTranspose_mul]
    calc x * y * G * (yᴴ * xᴴ) = x * (y * G * yᴴ) * xᴴ := by simp only [Matrix.mul_assoc]
      _ = (s * t) • G := by rw [e2, Matrix.mul_smul, Matrix.smul_mul, e1, smul_smul, mul_comm]

omit hS in
lemma acc_comm_sign {D D' : Op n} (hD : D ∈ accDressings F) (hD' : D' ∈ accDressings F) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * D' * Dᴴ = s • D' := by
  obtain ⟨c, x, z, -, hc⟩ := pauli_of_signnorm (acc_unitary F h91 hD') (acc_signnorm F h91 hD')
  obtain ⟨s, hs, e⟩ := acc_signnorm F h91 hD (pauliXZ x z) ⟨0, x, z, by simp⟩
  refine ⟨s, hs, ?_⟩
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, e, smul_comm]

omit hS in
lemma error_fix_acc {E D : Op n} (hE : E ∈ dataErrors F) (hD : D ∈ accDressings F) : Fix E D := by
  rcases hE with ⟨q, a, b, rfl⟩ | hE
  · have hEu := pauli_mul_ct (isPauli_single (n := n) q a b)
    induction hD using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨m, rfl⟩
      · have hg := good_dressing F h91 hx
        exact pauli_fix_of_signnorm (isPauli_single q a b) hg.1 hg.2.1
      · exact fix_smul hEu (fix_one hEu) _
    | one => exact fix_one hEu
    | mul x y _ _ hx hy => exact fix_mul hEu hx hy
  · exact factor_fix_acc F h91 hE.1 hD

omit hS in
lemma acc_mem_dressing {D : Op n} (hD : D ∈ dressings F) : D ∈ accDressings F :=
  Submonoid.subset_closure (Or.inl hD)

omit hS in
/-- `E U E† = ± D U` for a factor list and a data error. -/
lemma error_conj_list {E : Op n} (hE : E ∈ dataErrors F) (hEu : E * Eᴴ = 1) :
    ∀ L : List (Op n), (∀ U ∈ L, U ∈ factorSet F) →
      ∃ (σ : ℂ) (D : Op n), (σ = 1 ∨ σ = -1) ∧ D ∈ accDressings F ∧ E * L.prod * Eᴴ = σ • (D * L.prod) := by
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  intro L
  induction L with
  | nil => intro _; exact ⟨1, 1, Or.inl rfl, Submonoid.one_mem _, by simp [hEu]⟩
  | cons U L ih =>
    intro hL
    obtain ⟨σ, D, hσ, hD, e⟩ := ih (fun V hV => hL V (List.mem_cons_of_mem _ hV))
    have hU := hL U List.mem_cons_self
    have hUu := factor_unitary F hU
    have hUu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUu
    have hd : gcomm E U ∈ accDressings F := acc_mem_dressing F h91 (Or.inl ⟨E, hE, U, hU, rfl⟩)
    obtain ⟨τ, hτ, a1, -⟩ := factor_fix_acc F h91 hU hD
    refine ⟨σ * τ, gcomm E U * D, sign_mul hσ hτ, Submonoid.mul_mem _ hd hD, ?_⟩
    rw [List.prod_cons]
    have hEUE : E * U * Eᴴ = gcomm E U * U := by
      simp only [gcomm, Matrix.mul_assoc, hUu', Matrix.mul_one]
    calc E * (U * L.prod) * Eᴴ = (E * U * Eᴴ) * (E * L.prod * Eᴴ) := by
          simp only [Matrix.mul_assoc, mcl' hEu']
      _ = gcomm E U * (U * (σ • (D * L.prod))) := by rw [hEUE, e, Matrix.mul_assoc]
      _ = σ • (gcomm E U * ((U * D * Uᴴ) * (U * L.prod))) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc, mcl' hUu']
      _ = (σ * τ) • (gcomm E U * D * (U * L.prod)) := by
          rw [a1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

omit hS in
lemma error_conj_gen {E : Op n} (hE : E ∈ dataErrors F) (i : Fin n) :
    ∃ (σ : ℂ) (D : Op n), (σ = 1 ∨ σ = -1) ∧ D ∈ accDressings F ∧
      E * F.gen i * Eᴴ = σ • (D * F.gen i) := by
  have hEu : E * Eᴴ = 1 := by
    rcases hE with ⟨q, a, b, rfl⟩ | hE
    · exact pauli_mul_ct (isPauli_single q a b)
    · exact factor_unitary F hE.1
  rw [F.gen_eq i]
  exact error_conj_list F h91 hE hEu (F.factors i) (fun U hU => ⟨i, hU⟩)

/-- Signed products of dressed original generators. -/
def Word (X : Op n) : Prop :=
  ∃ (c : ℂ) (L : List (Op n × Fin n)), (c = 1 ∨ c = -1) ∧ (∀ x ∈ L, x.1 ∈ accDressings F) ∧
    X = c • (L.map (fun x => x.1 * F.gen x.2)).prod

omit h91 hS in
lemma word_gen (j : Fin n) : Word F (F.gen j) :=
  ⟨1, [(1, j)], Or.inl rfl, by simp [Submonoid.one_mem], by simp⟩

omit h91 hS in
lemma word_mul {X Y : Op n} (hX : Word F X) (hY : Word F Y) : Word F (X * Y) := by
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  obtain ⟨d, M, hd, hM, rfl⟩ := hY
  refine ⟨c * d, L ++ M, sign_mul hc hd, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hL x h
    · exact hM x h
  · rw [List.map_append, List.prod_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

omit h91 hS in
lemma word_sign {X : Op n} (hX : Word F X) {s : ℂ} (hs : s = 1 ∨ s = -1) : Word F (s • X) := by
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  exact ⟨s * c, L, sign_mul hs hc, hL, by rw [smul_smul]⟩

omit hS in
lemma word_letter_unitary {x : Op n × Fin n} (hx : x.1 ∈ accDressings F) :
    (x.1 * F.gen x.2) * (x.1 * F.gen x.2)ᴴ = 1 :=
  mul_unitary F h91 (acc_unitary F h91 hx) (gen_props F h91 x.2).1

omit hS in
lemma word_unitary {X : Op n} (hX : Word F X) : X * Xᴴ = 1 := by
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  have h := (fix_prod (L.map (fun x => x.1 * F.gen x.2)) (fun V hV => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hV
      exact word_letter_unitary F h91 (hL x hx)) (X := 1) (fun V hV => fix_one (by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hV
      exact word_letter_unitary F h91 (hL x hx)))).2
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
  rcases hc with rfl | rfl <;> simp

omit hS in
lemma word_error {X E : Op n} (hX : Word F X) (hE : E ∈ dataErrors F) : Word F (E * X * Eᴴ) := by
  have hEu : E * Eᴴ = 1 := by
    rcases hE with ⟨q, a, b, rfl⟩ | hE
    · exact pauli_mul_ct (isPauli_single q a b)
    · exact factor_unitary F hE.1
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply word_sign F _ hc
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.mul_one, hEu]; exact ⟨1, [], Or.inl rfl, by simp, by simp⟩
  | cons x L ih =>
    have hL' : ∀ y ∈ L, y.1 ∈ accDressings F := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hx := hL x List.mem_cons_self
    rw [List.map_cons, List.prod_cons]
    have e1 : E * (x.1 * F.gen x.2 * (L.map (fun x => x.1 * F.gen x.2)).prod) * Eᴴ =
        (E * x.1 * Eᴴ) * (E * F.gen x.2 * Eᴴ) * (E * (L.map (fun x => x.1 * F.gen x.2)).prod * Eᴴ) := by
      simp only [Matrix.mul_assoc, mcl' hEu']
    rw [e1]
    apply word_mul F _ (ih hL')
    obtain ⟨σ, hσ, a1, -⟩ := error_fix_acc F h91 hE hx
    obtain ⟨τ, D, hτ, hD, e2⟩ := error_conj_gen F h91 hE x.2
    rw [a1, e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine ⟨σ * τ, [(x.1 * D, x.2)], sign_mul hσ hτ, ?_, ?_⟩
    · intro y hy
      rw [List.mem_singleton.1 hy]
      exact Submonoid.mul_mem _ hx hD
    · simp [Matrix.mul_assoc]

omit hS in
lemma effMeasured_letter {M : Op n} (hM : M ∈ effMeasured F) :
    ∃ (σ : ℂ) (D : Op n) (i : Fin n), (σ = 1 ∨ σ = -1) ∧ D ∈ accDressings F ∧ M = σ • (D * F.gen i) := by
  obtain ⟨i, d, hd, rfl⟩ := hM
  have hdacc : ∀ k, d k ∈ accDressings F := by
    intro k
    rcases hd k with h | h
    · rw [h]; exact Submonoid.one_mem _
    · exact acc_mem_dressing F h91 h
  have hUf : ∀ k, (F.factors i).get k ∈ factorSet F := fun k => ⟨i, List.get_mem _ _⟩
  have key : ∀ (m : ℕ) (d U : Fin m → Op n), (∀ k, d k ∈ accDressings F) → (∀ k, U k ∈ factorSet F) →
      ∃ (σ : ℂ) (D : Op n), (σ = 1 ∨ σ = -1) ∧ D ∈ accDressings F ∧
        (List.ofFn (fun k => d k * U k)).prod = σ • (D * (List.ofFn U).prod) := by
    intro m
    induction m with
    | zero => intro d U _ _; exact ⟨1, 1, Or.inl rfl, Submonoid.one_mem _, by simp⟩
    | succ m ih =>
      intro d U hd hU
      obtain ⟨σ, D, hσ, hD, e⟩ := ih (fun k => d k.succ) (fun k => U k.succ) (fun k => hd k.succ)
        (fun k => hU k.succ)
      obtain ⟨τ, hτ, a1, -⟩ := factor_fix_acc F h91 (hU 0) hD
      have hUu := factor_unitary F (hU 0)
      have hUu' : (U 0)ᴴ * U 0 = 1 := mul_eq_one_comm.mp hUu
      refine ⟨σ * τ, d 0 * D, sign_mul hσ hτ, Submonoid.mul_mem _ (hd 0) hD, ?_⟩
      simp only [List.ofFn_succ, List.prod_cons]
      rw [Matrix.mul_assoc, e]
      calc d 0 * (U 0 * σ • (D * (List.ofFn fun k => U k.succ).prod))
          = σ • (d 0 * ((U 0 * D * (U 0)ᴴ) * (U 0 * (List.ofFn fun k => U k.succ).prod))) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc, mcl' hUu']
        _ = (σ * τ) • (d 0 * D * (U 0 * (List.ofFn fun k => U k.succ).prod)) := by
            rw [a1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  obtain ⟨σ, D, hσ, hD, e⟩ := key _ d (fun k => (F.factors i).get k) hdacc hUf
  rw [List.ofFn_get, ← F.gen_eq i] at e
  exact ⟨σ, D, i, hσ, hD, e⟩

omit h91 hS in
lemma word_effMeasured' {M : Op n} (h : ∃ (σ : ℂ) (D : Op n) (i : Fin n), (σ = 1 ∨ σ = -1) ∧
    D ∈ accDressings F ∧ M = σ • (D * F.gen i)) : Word F M := by
  obtain ⟨σ, D, i, hσ, hD, rfl⟩ := h
  exact ⟨σ, [(D, i)], hσ, by simpa using hD, by simp⟩

/-! ### Signed products of generator commutators -/

/-- `± ∏ [G_a, G_b]`. -/
def PB (Y : Op n) : Prop :=
  ∃ (s : ℂ) (L : List (Fin n × Fin n)), (s = 1 ∨ s = -1) ∧
    Y = s • (L.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod

omit h91 hS in
lemma PB_one : PB F 1 := ⟨1, [], Or.inl rfl, by simp⟩

omit h91 hS in
lemma PB_mul {X Y : Op n} (hX : PB F X) (hY : PB F Y) {u : ℂ} (hu : u = 1 ∨ u = -1) :
    PB F (u • (X * Y)) := by
  obtain ⟨s, L, hs, rfl⟩ := hX
  obtain ⟨t, M, ht, rfl⟩ := hY
  refine ⟨u * s * t, L ++ M, sign_mul (sign_mul hu hs) ht, ?_⟩
  rw [List.map_append, List.prod_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]

omit h91 hS in
lemma PB_Bgc {Y : Op n} (hY : PB F Y) : Y ∈ Bgc F ∨ -Y ∈ Bgc F := by
  obtain ⟨s, L, hs, rfl⟩ := hY
  have hmem : (L.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod ∈ Bgc F := by
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨p.1, p.2, rfl⟩
  rcases hs with rfl | rfl
  · left; rw [one_smul]; exact hmem
  · right; rw [neg_one_smul, neg_neg]; exact hmem

lemma PB_psi {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) {Y : Op n} (hY : PB F Y) :
    Y *ᵥ ψ = ψ ∨ Y *ᵥ ψ = -ψ := by
  obtain ⟨s, L, hs, rfl⟩ := hY
  have hL : (L.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod *ᵥ ψ = ψ ∨
      (L.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod *ᵥ ψ = -ψ := by
    induction L with
    | nil => left; simp
    | cons p L ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rcases ih with h | h <;> rcases inv_reach F h91 ψ₀ hS hR p.1 p.2 with h' | h'
      · left; rw [h, h']
      · right; rw [h, h']
      · right; rw [h, Matrix.mulVec_neg, h']
      · left; rw [h, Matrix.mulVec_neg, h', neg_neg]
  rw [Matrix.smul_mulVec]
  rcases hL with h | h <;> rcases hs with rfl | rfl
  · left; rw [h, one_smul]
  · right; rw [h, neg_one_smul]
  · right; rw [h, one_smul]
  · left; rw [h, neg_one_smul, neg_neg]

/-- A letter commutes with every generator commutator. -/
lemma letter_comm_B {x : Op n × Fin n} (hx : x.1 ∈ accDressings F) (k l : Fin n) :
    Commute (x.1 * F.gen x.2) (gcomm (F.gen k) (F.gen l)) := by
  have h1 : Commute x.1 (gcomm (F.gen k) (F.gen l)) := (acc_props F h91 k k l hx).2.2.symm
  have h2 : Commute (F.gen x.2) (gcomm (F.gen k) (F.gen l)) := by
    have e := gen_B F h91 ψ₀ hS x.2 k l
    have hGu := (gen_props F h91 x.2).1
    have hGu' : (F.gen x.2)ᴴ * F.gen x.2 = 1 := mul_eq_one_comm.mp hGu
    show F.gen x.2 * gcomm (F.gen k) (F.gen l) = gcomm (F.gen k) (F.gen l) * F.gen x.2
    calc F.gen x.2 * gcomm (F.gen k) (F.gen l)
        = F.gen x.2 * gcomm (F.gen k) (F.gen l) * ((F.gen x.2)ᴴ * F.gen x.2) := by
          rw [hGu', Matrix.mul_one]
      _ = (F.gen x.2 * gcomm (F.gen k) (F.gen l) * (F.gen x.2)ᴴ) * F.gen x.2 := by
          simp only [Matrix.mul_assoc]
      _ = gcomm (F.gen k) (F.gen l) * F.gen x.2 := by rw [e]
  exact h1.mul_left h2

lemma word_comm_PB {X Y : Op n} (hX : Word F X) (hY : PB F Y) : Commute X Y := by
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  obtain ⟨s, M, hs, rfl⟩ := hY
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.list_prod_left
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  exact letter_comm_B F h91 ψ₀ hS (hL x hx) p.1 p.2

/-- The commutator of two letters. -/
lemma letter_letter {D D' : Op n} (hD : D ∈ accDressings F) (hD' : D' ∈ accDressings F) (i j : Fin n) :
    PB F (gcomm (D * F.gen i) (D' * F.gen j)) := by
  obtain ⟨hDu, _, hDc⟩ := acc_props F h91 i i j hD
  obtain ⟨hD'u, ⟨σ1, hσ1, f1, -⟩, hD'c⟩ := acc_props F h91 i i j hD'
  obtain ⟨-, ⟨σ2, hσ2, f2, -⟩, -⟩ := acc_props F h91 j i j hD
  have hGiu := (gen_props F h91 i).1
  have hGiu' : (F.gen i)ᴴ * F.gen i = 1 := mul_eq_one_comm.mp hGiu
  have hGju := (gen_props F h91 j).1
  have hGju' : (F.gen j)ᴴ * F.gen j = 1 := mul_eq_one_comm.mp hGju
  have hDu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hDu
  have hD'u' : D'ᴴ * D' = 1 := mul_eq_one_comm.mp hD'u
  set B := gcomm (F.gen i) (F.gen j) with hB
  -- `G_i D' = σ1 D' G_i`
  have e1 : F.gen i * D' = σ1 • (D' * F.gen i) := by
    calc F.gen i * D' = F.gen i * D' * ((F.gen i)ᴴ * F.gen i) := by rw [hGiu', Matrix.mul_one]
      _ = (F.gen i * D' * (F.gen i)ᴴ) * F.gen i := by simp only [Matrix.mul_assoc]
      _ = σ1 • (D' * F.gen i) := by rw [f1, Matrix.smul_mul]
  -- `Dᴴ (G_j)ᴴ = σ2 (G_j)ᴴ Dᴴ`
  have hσ2s : star σ2 = σ2 := by rcases hσ2 with rfl | rfl <;> simp
  have e2 : Dᴴ * (F.gen j)ᴴ = σ2 • ((F.gen j)ᴴ * Dᴴ) := by
    have h := congrArg Matrix.conjTranspose (show F.gen j * D = σ2 • (D * F.gen j) by
      calc F.gen j * D = F.gen j * D * ((F.gen j)ᴴ * F.gen j) := by rw [hGju', Matrix.mul_one]
        _ = (F.gen j * D * (F.gen j)ᴴ) * F.gen j := by simp only [Matrix.mul_assoc]
        _ = σ2 • (D * F.gen j) := by rw [f2, Matrix.smul_mul])
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hσ2s] at h
    exact h
  obtain ⟨s, hs, hDD'⟩ := acc_comm_sign F h91 hD hD'
  refine ⟨σ1 * σ2 * s, [(i, j)], sign_mul (sign_mul hσ1 hσ2) hs, ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have hc1 : D' * B = B * D' := hD'c.eq.symm
  have hc2 : D * B = B * D := hDc.eq.symm
  calc gcomm (D * F.gen i) (D' * F.gen j)
      = D * ((F.gen i * D') * (F.gen j * ((F.gen i)ᴴ * ((Dᴴ * (F.gen j)ᴴ) * D'ᴴ)))) := by
        simp only [gcomm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (σ1 * σ2) • (D * (D' * (B * (Dᴴ * D'ᴴ)))) := by
        rw [e1, e2, hB]
        simp only [gcomm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm σ2 σ1]
    _ = (σ1 * σ2) • (B * ((D * D' * Dᴴ) * D'ᴴ)) := by
        congr 1
        rw [← Matrix.mul_assoc D' B, hc1, Matrix.mul_assoc B, ← Matrix.mul_assoc D B, hc2]
        simp only [Matrix.mul_assoc]
    _ = (σ1 * σ2 * s) • B := by
        rw [hDD', Matrix.smul_mul, hD'u, Matrix.mul_smul, Matrix.mul_one, smul_smul]

omit h91 hS in
lemma gcomm_mul_right {A X Y : Op n} (hA : Aᴴ * A = 1) (hX : Xᴴ * X = 1) :
    gcomm A (X * Y) = gcomm A X * (X * gcomm A Y * Xᴴ) := by
  simp only [gcomm, Matrix.conjTranspose_mul, Matrix.mul_assoc, mcl' hX, mcl' hA]

omit h91 hS in
lemma gcomm_smul_right {A X : Op n} {c : ℂ} (hc : c = 1 ∨ c = -1) : gcomm A (c • X) = gcomm A X := by
  rcases hc with rfl | rfl
  · rw [one_smul]
  · simp only [gcomm, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp

omit h91 hS in
lemma gcomm_smul_left {A X : Op n} {c : ℂ} (hc : c = 1 ∨ c = -1) : gcomm (c • A) X = gcomm A X := by
  rcases hc with rfl | rfl
  · rw [one_smul]
  · simp only [gcomm, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp

lemma letter_word {D : Op n} (hD : D ∈ accDressings F) (i : Fin n) {X : Op n} (hX : Word F X) :
    PB F (gcomm (D * F.gen i) X) := by
  have hAu := mul_unitary F h91 (acc_unitary F h91 hD) (gen_props F h91 i).1
  have hAu' : (D * F.gen i)ᴴ * (D * F.gen i) = 1 := mul_eq_one_comm.mp hAu
  obtain ⟨c, L, hc, hL, rfl⟩ := hX
  rw [gcomm_smul_right hc]
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, gcomm, Matrix.mul_one, Matrix.conjTranspose_one, hAu]
    exact PB_one F
  | cons x L ih =>
    have hL' : ∀ y ∈ L, y.1 ∈ accDressings F := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hx := hL x List.mem_cons_self
    have hxu := word_letter_unitary F h91 hx
    have hxu' : (x.1 * F.gen x.2)ᴴ * (x.1 * F.gen x.2) = 1 := mul_eq_one_comm.mp hxu
    rw [List.map_cons, List.prod_cons, gcomm_mul_right hAu' hxu']
    have hrest := ih hL'
    have hcomm : (x.1 * F.gen x.2) * gcomm (D * F.gen i) (L.map (fun x => x.1 * F.gen x.2)).prod *
        (x.1 * F.gen x.2)ᴴ = gcomm (D * F.gen i) (L.map (fun x => x.1 * F.gen x.2)).prod := by
      have hw : Word F (x.1 * F.gen x.2) := ⟨1, [x], Or.inl rfl, by simpa using hx, by simp⟩
      rw [(word_comm_PB F h91 ψ₀ hS hw hrest).eq, Matrix.mul_assoc, hxu, Matrix.mul_one]
    rw [hcomm]
    have := PB_mul F (letter_letter F h91 ψ₀ hS hD hx i x.2) hrest (Or.inl rfl)
    rwa [one_smul] at this

lemma reach_word {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) : ∀ j, Word F (G j) := by
  induction hR with
  | init => exact word_gen F
  | @error ψ G E _ hE ih => intro j; exact word_error F h91 (ih j) hE
  | @measRandom ψ G M p b _ hM _ _ _ ih =>
    intro j
    simp only [pivotUpdate]
    split_ifs
    · apply word_sign F (word_effMeasured' F (effMeasured_letter F h91 hM))
      cases b <;> simp [sgn]
    · exact word_mul F (ih j) (ih p)
    · exact ih j
  | @measOther ψ G M b _ _ _ _ _ ih => exact ih


/-! ### Norms and stabilization -/

omit h91 hS in
lemma sqNorm_eq (v : Vec n) : (sqNorm v : ℂ) = star v ⬝ᵥ v := by
  unfold sqNorm
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

omit h91 hS in
lemma unitary_dot {U : Op n} (hU : Uᴴ * U = 1) (v w : Vec n) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

omit h91 hS in
lemma sqNorm_unitary {U : Op n} (hU : Uᴴ * U = 1) (v : Vec n) : sqNorm (U *ᵥ v) = sqNorm v := by
  have h := unitary_dot hU v v
  rw [← sqNorm_eq, ← sqNorm_eq] at h
  exact_mod_cast h

omit h91 hS in
lemma stab_ct {G : Op n} {ψ : Vec n} (hG : G * Gᴴ = 1) (h : G *ᵥ ψ = ψ) : Gᴴ *ᵥ ψ = ψ := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  calc Gᴴ *ᵥ ψ = Gᴴ *ᵥ (G *ᵥ ψ) := by rw [h]
    _ = ψ := by rw [Matrix.mulVec_mulVec, hG', Matrix.one_mulVec]

omit h91 hS in
lemma comm_act {M G : Op n} {ψ : Vec n} (hMh : Mᴴ = M) (hMM : M * M = 1) (hG : G * Gᴴ = 1)
    (hGψ : G *ᵥ ψ = ψ) {s : ℂ} (h : gcomm M G *ᵥ ψ = s • ψ) : G *ᵥ (M *ᵥ ψ) = s • (M *ᵥ ψ) := by
  have h1 : gcomm M G *ᵥ ψ = M *ᵥ (G *ᵥ (M *ᵥ ψ)) := by
    simp only [gcomm, hMh, ← Matrix.mulVec_mulVec, stab_ct hG hGψ]
  rw [h1] at h
  calc G *ᵥ (M *ᵥ ψ) = M *ᵥ (M *ᵥ (G *ᵥ (M *ᵥ ψ))) := by
        conv_rhs => rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    _ = M *ᵥ (s • ψ) := by rw [h]
    _ = s • (M *ᵥ ψ) := Matrix.mulVec_smul _ _ _

omit h91 hS in
lemma proj_mulVec (b : Bool) (M : Op n) (ψ : Vec n) :
    proj b M *ᵥ ψ = (1 / 2 : ℂ) • (ψ + sgn b • (M *ᵥ ψ)) := by
  simp only [proj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

omit h91 hS in
lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

omit h91 hS in
lemma sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

omit h91 hS in
lemma star_sgn (b : Bool) : star (sgn b) = sgn b := by cases b <;> simp [sgn]

omit h91 hS in
/-- The core computation of Proposition 2. -/
lemma prop2_core {G : Fin n → Op n} {ψ : Vec n} {M : Op n} {p : Fin n} (hMh : Mᴴ = M) (hMM : M * M = 1)
    (hGu : ∀ j, G j * (G j)ᴴ = 1) (hGψ : ∀ j, G j *ᵥ ψ = ψ) (hψ : IsUnitVec ψ)
    (hdich : ∀ j, EffComm M (G j) ψ ∨ EffAnti M (G j) ψ) (hp : EffAnti M (G p) ψ) :
    (∀ b : Bool, bornProb b M ψ = 1 / 2) ∧
      ∀ (b : Bool) (j : Fin n), pivotUpdate G M p b ψ j *ᵥ postState b M ψ = postState b M ψ := by
  have hMu : M * Mᴴ = 1 := by rw [hMh]; exact hMM
  have hMu' : Mᴴ * M = 1 := by rw [hMh]; exact hMM
  have hpM : G p *ᵥ (M *ᵥ ψ) = (-1 : ℂ) • (M *ᵥ ψ) :=
    comm_act hMh hMM (hGu p) (hGψ p) (by rw [neg_one_smul]; exact hp)
  -- `⟨ψ, Mψ⟩ = 0`
  have horth : star ψ ⬝ᵥ (M *ᵥ ψ) = 0 := by
    have hGp' : (G p)ᴴ * G p = 1 := mul_eq_one_comm.mp (hGu p)
    have e1 : star ψ ⬝ᵥ (M *ᵥ ψ) = star (G p *ᵥ ψ) ⬝ᵥ (G p *ᵥ (M *ᵥ ψ)) := by
      rw [unitary_dot hGp']
    rw [hGψ p, hpM, dotProduct_smul, smul_eq_mul] at e1
    have : (2 : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) = 0 := by linear_combination e1
    simpa using this
  have horth' : star (M *ᵥ ψ) ⬝ᵥ ψ = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hMh, horth]
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by rw [← sqNorm_eq, hψ]; simp
  have hMψ1 : star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ) = 1 := by rw [unitary_dot hMu', hψ1]
  have hborn : ∀ b : Bool, bornProb b M ψ = 1 / 2 := by
    intro b
    have h : (bornProb b M ψ : ℂ) = 1 / 2 := by
      unfold bornProb
      rw [sqNorm_eq, proj_mulVec]
      simp only [star_smul, smul_dotProduct, dotProduct_smul, star_add, add_dotProduct, dotProduct_add,
        smul_eq_mul, horth, horth', hψ1, hMψ1, star_sgn]
      have := sgn_sq b
      simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
      linear_combination (1 / 4 : ℂ) * this
    have h' : ((bornProb b M ψ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by rw [h]; push_cast; ring
    exact_mod_cast h'
  refine ⟨hborn, fun b j => ?_⟩
  -- `postState = c • Π_b ψ`
  unfold postState
  rw [Matrix.mulVec_smul]
  congr 1
  rw [proj_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [pivotUpdate]
  split_ifs with hj hanti
  · -- the pivot
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [smul_smul (sgn b) (sgn b) ψ, sgn_sq, one_smul]
    simp only [smul_add]
    abel
  · -- anticommuting generator: `G_j G_p`
    have hjM : G j *ᵥ (M *ᵥ ψ) = (-1 : ℂ) • (M *ᵥ ψ) :=
      comm_act hMh hMM (hGu j) (hGψ j) (by rw [neg_one_smul]; exact hanti)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGψ p, hGψ j, hpM, Matrix.mulVec_smul, hjM,
      smul_smul]
    norm_num
  · -- commuting generator
    have hc : EffComm M (G j) ψ := (hdich j).resolve_right hanti
    have hjM : G j *ᵥ (M *ᵥ ψ) = (1 : ℂ) • (M *ᵥ ψ) :=
      comm_act hMh hMM (hGu j) (hGψ j) (by rw [one_smul]; exact hc)
    rw [hGψ j, hjM, one_smul]

omit h91 hS in
lemma postState_unit {b : Bool} {M : Op n} {ψ : Vec n} (h : bornProb b M ψ ≠ 0) :
    IsUnitVec (postState b M ψ) := by
  unfold IsUnitVec postState
  set v := proj b M *ᵥ ψ with hv
  have hbp : bornProb b M ψ = sqNorm v := rfl
  have hpos : 0 < sqNorm v := by
    rw [← hbp]
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm h)
  have e : sqNorm ((((Real.sqrt (bornProb b M ψ) : ℝ) : ℂ)⁻¹) • v) =
      ((Real.sqrt (sqNorm v))⁻¹) ^ 2 * sqNorm v := by
    unfold sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hbp]
    rfl
  rw [e, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma dich {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) {M : Op n} (hM : M ∈ effMeasured F) :
    ∀ j, EffComm M (G j) ψ ∨ EffAnti M (G j) ψ := by
  intro j
  obtain ⟨σ, D, i, hσ, hD, rfl⟩ := effMeasured_letter F h91 hM
  have hPB : PB F (gcomm (σ • (D * F.gen i)) (G j)) := by
    rw [gcomm_smul_left hσ]
    exact letter_word F h91 ψ₀ hS hD i (reach_word F h91 ψ₀ hS hR j)
  exact PB_psi F h91 ψ₀ hS hR hPB

omit hS in
lemma M_props {M : Op n} (hM : M ∈ effMeasured F) (hMh : Mᴴ = M) : M * M = 1 := by
  have h := word_unitary F h91 (word_effMeasured' F (effMeasured_letter F h91 hM))
  rwa [hMh] at h

lemma reach_inv {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) :
    (∀ j, G j *ᵥ ψ = ψ) ∧ IsUnitVec ψ := by
  induction hR with
  | init => exact ⟨hS.2.2.2.2, hS.2.2.2.1⟩
  | @error ψ G E _ hE ih =>
    have hEu : E * Eᴴ = 1 := by
      rcases hE with ⟨q, a, b, rfl⟩ | hE
      · exact pauli_mul_ct (isPauli_single q a b)
      · exact factor_unitary F hE.1
    have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
    refine ⟨fun j => ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hEu', Matrix.mul_one,
        ← Matrix.mulVec_mulVec, ih.1 j]
    · unfold IsUnitVec; rw [sqNorm_unitary hEu']; exact ih.2
  | @measRandom ψ G M p b hR' hM hMh hp hb ih =>
    have hMM := M_props F h91 hM hMh
    have hGu : ∀ j, G j * (G j)ᴴ = 1 := fun j => word_unitary F h91 (reach_word F h91 ψ₀ hS hR' j)
    exact ⟨(prop2_core hMh hMM hGu ih.1 ih.2 (dich F h91 ψ₀ hS hR' hM) hp).2 b, postState_unit hb⟩
  | @measOther ψ G M b hR' hM hMh hnot hb ih =>
    have hMM := M_props F h91 hM hMh
    refine ⟨fun j => ?_, postState_unit hb⟩
    have hGu := word_unitary F h91 (reach_word F h91 ψ₀ hS hR' j)
    have hc : EffComm M (G j) ψ := (dich F h91 ψ₀ hS hR' hM j).resolve_right (hnot j)
    have hjM : G j *ᵥ (M *ᵥ ψ) = (1 : ℂ) • (M *ᵥ ψ) :=
      comm_act hMh hMM hGu (ih.1 j) (by rw [one_smul]; exact hc)
    unfold postState
    rw [Matrix.mulVec_smul, proj_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      ih.1 j, hjM, one_smul]

end L2

end B1P

namespace X41
open B1P

variable {n : ℕ}

lemma sg_inj {a b : ZMod 2} (h : sg a = sg b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [sg_zero, sg_one] at h; norm_num at h
  · rw [sg_zero, sg_one] at h; norm_num at h
  · rfl

lemma pXZ_ne_zero (x z : Fin n → ZMod 2) : pauliXZ x z ≠ 0 := by
  intro h
  have := pXZ_mul_ct x z
  rw [h, Matrix.zero_mul] at this
  have h1 := congrFun (congrFun this 0) 0
  simp at h1

lemma smul_cancel_unitary {a b : ℂ} {A : Op n} (hA : A * Aᴴ = 1) (h : a • A = b • A) : a = b := by
  have := congrArg (· * Aᴴ) h
  simp only [Matrix.smul_mul, hA] at this
  exact scalar_eq this

lemma pXZ_comm_iff (x z y w : Fin n → ZMod 2) :
    pauliXZ x z * pauliXZ y w = pauliXZ y w * pauliXZ x z ↔ z ⬝ᵥ y = w ⬝ᵥ x := by
  rw [pXZ_mul, pXZ_mul, add_comm y x, add_comm w z]
  constructor
  · intro h
    exact sg_inj (smul_cancel_unitary (pXZ_mul_ct (x + y) (z + w)) h)
  · intro h; rw [h]

lemma pXZ_anti_of (x z y w : Fin n → ZMod 2) (h : z ⬝ᵥ y ≠ w ⬝ᵥ x) :
    pauliXZ x z * pauliXZ y w = -(pauliXZ y w * pauliXZ x z) := by
  rw [pXZ_mul, pXZ_mul, add_comm y x, add_comm w z]
  have : sg (z ⬝ᵥ y) = - sg (w ⬝ᵥ x) := by
    rcases zmod2_cases (z ⬝ᵥ y) with h1 | h1 <;> rcases zmod2_cases (w ⬝ᵥ x) with h2 | h2 <;>
      rw [h1, h2] at h ⊢ <;> simp_all [sg_zero, sg_one]
  rw [this, neg_smul]

/-- Uniqueness of the Pauli-string representation up to a nonzero scalar. -/
lemma pXZ_repr {c c' : ℂ} {x z x' z' : Fin n → ZMod 2} (hc : c ≠ 0)
    (h : c • pauliXZ x z = c' • pauliXZ x' z') : x = x' ∧ z = z' := by
  have hx : x = x' := by
    by_contra hne
    have e := congrFun (congrFun h x) 0
    rw [Matrix.smul_apply, Matrix.smul_apply, pXZ_apply, pXZ_apply, zero_add, zero_add, if_pos rfl,
      if_neg hne, smul_eq_mul, smul_eq_mul, mul_zero, dotProduct_zero, sg_zero, mul_one] at e
    exact hc e
  subst hx
  refine ⟨rfl, ?_⟩
  have e0 := congrFun (congrFun h x) 0
  rw [Matrix.smul_apply, Matrix.smul_apply, pXZ_apply, pXZ_apply, zero_add, if_pos rfl, if_pos rfl,
    smul_eq_mul, smul_eq_mul, dotProduct_zero, dotProduct_zero, sg_zero, mul_one, mul_one] at e0
  subst e0
  funext q
  have e := congrFun (congrFun h (Pi.single q 1 + x)) (Pi.single q 1)
  rw [Matrix.smul_apply, Matrix.smul_apply, pXZ_apply, pXZ_apply, if_pos rfl, if_pos rfl,
    smul_eq_mul, smul_eq_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at e
  exact sg_inj (mul_left_cancel₀ hc e)

/-! ### The dressing-axis Paulis `Q(c)` -/

lemma Qop_def (Q : Fin n → ZMod 2 × ZMod 2) (c : Fin n → ZMod 2) :
    Qop Q c = (Complex.I ^ (∑ q, (c q * (Q q).1 * (Q q).2).val)) •
      pauliXZ (fun q => c q * (Q q).1) (fun q => c q * (Q q).2) := rfl

lemma I_pow_ne (k : ℕ) : (Complex.I ^ k : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

lemma pXZ_of_Qop (Q : Fin n → ZMod 2 × ZMod 2) (c : Fin n → ZMod 2) :
    pauliXZ (fun q => c q * (Q q).1) (fun q => c q * (Q q).2) =
      (Complex.I ^ (∑ q, (c q * (Q q).1 * (Q q).2).val))⁻¹ • Qop Q c := by
  rw [Qop_def, smul_smul, inv_mul_cancel₀ (I_pow_ne _), one_smul]

lemma Qop_zero (Q : Fin n → ZMod 2 × ZMod 2) : Qop Q 0 = 1 := by
  rw [Qop_def]
  simp only [Pi.zero_apply, zero_mul, ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul]
  unfold pauliXZ
  rw [show (fun _ : Fin n => (0 : ZMod 2)) = 0 from rfl, pX_zero, pZ_zero, Matrix.one_mul]

/-- `Q(c)`-type operators up to a scalar. -/
def QD (Q : Fin n → ZMod 2 × ZMod 2) (Y : Op n) : Prop :=
  ∃ (μ : ℂ) (c : Fin n → ZMod 2), Y = μ • Qop Q c

lemma QD_mul {Q : Fin n → ZMod 2 × ZMod 2} {X Y : Op n} (hX : QD Q X) (hY : QD Q Y) :
    QD Q (X * Y) := by
  obtain ⟨μ, c, rfl⟩ := hX
  obtain ⟨ν, d, rfl⟩ := hY
  rw [Qop_def, Qop_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    pXZ_mul]
  have e1 : (fun q => c q * (Q q).1) + (fun q => d q * (Q q).1) = fun q => (c + d) q * (Q q).1 := by
    funext q; simp [add_mul]
  have e2 : (fun q => c q * (Q q).2) + (fun q => d q * (Q q).2) = fun q => (c + d) q * (Q q).2 := by
    funext q; simp [add_mul]
  rw [e1, e2, pXZ_of_Qop]
  simp only [smul_smul]
  exact ⟨_, c + d, rfl⟩

lemma QD_smul {Q : Fin n → ZMod 2 × ZMod 2} {X : Op n} (hX : QD Q X) (a : ℂ) : QD Q (a • X) := by
  obtain ⟨μ, c, rfl⟩ := hX
  exact ⟨a * μ, c, by rw [smul_smul]⟩

lemma QD_one (Q : Fin n → ZMod 2 × ZMod 2) : QD Q (1 : Op n) := ⟨1, 0, by rw [Qop_zero, one_smul]⟩

lemma sg_sum' (s : Finset (Fin n)) (t : Fin n → ZMod 2) :
    sg (∑ q ∈ s, t q) = (-1 : ℂ) ^ (∑ q ∈ s, (t q).val) := by
  induction s using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sg_add, ih, pow_add]; rfl

lemma sg_sum (t : Fin n → ZMod 2) : sg (∑ q, t q) = (-1 : ℂ) ^ (∑ q, (t q).val) := sg_sum' _ t

lemma Qop_sq (Q : Fin n → ZMod 2 × ZMod 2) (c : Fin n → ZMod 2) : Qop Q c * Qop Q c = 1 := by
  rw [Qop_def, Matrix.smul_mul, Matrix.mul_smul, pXZ_sq, smul_smul, smul_smul]
  have hd : (fun q => c q * (Q q).2) ⬝ᵥ (fun q => c q * (Q q).1) =
      ∑ q, (c q * (Q q).1 * (Q q).2) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    generalize c q = a; generalize (Q q).1 = b; generalize (Q q).2 = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl
  rw [hd, sg_sum, ← pow_add, ← two_mul, pow_mul, Complex.I_sq, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma Qop_comm (Q : Fin n → ZMod 2 × ZMod 2) (c d : Fin n → ZMod 2) :
    Qop Q c * Qop Q d = Qop Q d * Qop Q c := by
  rw [Qop_def, Qop_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [(pXZ_comm_iff _ _ _ _).2, mul_comm]
  simp only [dotProduct]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  ring

lemma Qop_unitary (Q : Fin n → ZMod 2 × ZMod 2) (c : Fin n → ZMod 2) :
    Qop Q c * (Qop Q c)ᴴ = 1 := by
  rw [Qop_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, pXZ_mul_ct, smul_smul,
    mul_comm, I_pow_star_mul, one_smul]

/-- A Pauli string commuting with every `Q_q` is a `Q(c)` up to a scalar. -/
lemma QD_of_comm (Q : Fin n → ZMod 2 × ZMod 2) (hQ : ∀ q, Q q ≠ 0) (a : ℂ) (x z : Fin n → ZMod 2)
    (h : ∀ q, pauliXZ x z * singlePauli q (Q q).1 (Q q).2 =
      singlePauli q (Q q).1 (Q q).2 * pauliXZ x z) :
    QD Q (a • pauliXZ x z) := by
  have hq : ∀ q, z q * (Q q).1 = (Q q).2 * x q := by
    intro q
    have := (pXZ_comm_iff _ _ _ _).1 (h q)
    simpa [singlePauli, dotProduct_single, single_dotProduct] using this
  let c : Fin n → ZMod 2 := fun q => if x q = 0 ∧ z q = 0 then 0 else 1
  have key : ∀ q, x q = c q * (Q q).1 ∧ z q = c q * (Q q).2 := by
    intro q
    have h1 := hq q
    have h2 := hQ q
    simp only [c]
    revert h1 h2
    generalize x q = a1; generalize z q = a2; generalize Q q = p
    obtain ⟨p1, p2⟩ := p
    rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;>
      rcases zmod2_cases p1 with rfl | rfl <;> rcases zmod2_cases p2 with rfl | rfl <;> decide
  have ex : x = fun q => c q * (Q q).1 := funext fun q => (key q).1
  have ez : z = fun q => c q * (Q q).2 := funext fun q => (key q).2
  rw [ex, ez, pXZ_of_Qop, smul_smul]
  exact ⟨_, c, rfl⟩

end X41

namespace X41
open B1P

variable {n : ℕ}

/-- The local dressing axis `Q_q` as a single-qubit Pauli. -/
noncomputable def Qs (Q : Fin n → ZMod 2 × ZMod 2) (q : Fin n) : Op n :=
  singlePauli q (Q q).1 (Q q).2

lemma Qs_pauli (Q : Fin n → ZMod 2 × ZMod 2) (q : Fin n) : IsPauli (Qs Q q) := isPauli_single _ _ _

lemma unit_ne_zero {A : Op n} (hA : A * Aᴴ = 1) : A ≠ 0 := by
  intro h; rw [h, Matrix.zero_mul] at hA
  have := congrFun (congrFun hA 0) 0; simp at this

lemma conj_of_gcomm {R C : Op n} {l : ℂ} (hC : C * Cᴴ = 1) (h : gcomm R C = l • 1) :
    R * C * Rᴴ = l • C := by
  have hC' : Cᴴ * C = 1 := mul_eq_one_comm.mp hC
  calc R * C * Rᴴ = R * C * Rᴴ * Cᴴ * C := by rw [Matrix.mul_assoc _ Cᴴ C, hC', Matrix.mul_one]
    _ = l • C := by rw [show R * C * Rᴴ * Cᴴ = gcomm R C from rfl, h, Matrix.smul_mul, Matrix.one_mul]

lemma sq_one_of_conj {R C : Op n} {l : ℂ} (hR : IsPauli R) (hC : C * Cᴴ = 1)
    (h : R * C * Rᴴ = l • C) : l = 1 ∨ l = -1 := by
  obtain ⟨s, hs, hsq⟩ := pauli_sq hR
  have hsq' : Rᴴ * Rᴴ = s • 1 := by
    rw [← Matrix.conjTranspose_mul, hsq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rcases hs with rfl | rfl <;> simp
  have e : R * (R * C * Rᴴ) * Rᴴ = (l * l) • C := by
    rw [h, Matrix.mul_smul, Matrix.smul_mul, h, smul_smul]
  have e2 : R * (R * C * Rᴴ) * Rᴴ = (s * s) • C := by
    calc R * (R * C * Rᴴ) * Rᴴ = (R * R) * C * (Rᴴ * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = (s * s) • C := by
        rw [hsq, hsq']; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_smul]
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [e2, hss] at e
  have hll : l * l = 1 := (smul_cancel_unitary hC (by rw [← e, one_smul])).symm
  have : (l - 1) * (l + 1) = 0 := by linear_combination hll
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

section K
variable (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
  (hw1 : ∀ D ∈ pauliDressings F, IsPauliWeightLE D 1)
  (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D')
  (hQ : IsDressingAxis F Q)

include hw1 h91 hQ in
/-- Key lemma: every Clifford factor is conjugated by every dressing axis `Q_q` to `±` itself. -/
lemma K_conj (q : Fin n) {C : Op n} (hC : C ∈ LC F) :
    ∃ l : ℂ, (l = 1 ∨ l = -1) ∧ Qs Q q * C * (Qs Q q)ᴴ = l • C := by
  have hCu : C * Cᴴ = 1 := clifford_unitary (LC_clifford F hC)
  have hCu' : Cᴴ * C = 1 := mul_eq_one_comm.mp hCu
  by_cases ht : ∃ w ∈ pauliDressings F, ∃ (k : ℕ) (x z : Fin n → ZMod 2),
      w = (Complex.I ^ k) • pauliXZ x z ∧ (x q ≠ 0 ∨ z q ≠ 0)
  · -- touched qubit: `Q_q` is (up to phase) a Pauli dressing
    obtain ⟨w, hw, k, x, z, hwe, hxz⟩ := ht
    obtain ⟨k', x', z', hwe', hwt⟩ := hw1 w hw
    obtain ⟨rfl, rfl⟩ := pXZ_repr (I_pow_ne k) (hwe.symm.trans hwe')
    have hax := hQ.2 w hw _ x z (I_pow_ne k) hwe
    have hzero : ∀ q', q' ≠ q → x q' = 0 ∧ z q' = 0 := by
      intro q' hq'
      by_contra hne
      have hmem : ∀ r, (x r ≠ 0 ∨ z r ≠ 0) →
          r ∈ (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0) := by
        intro r hr; simp [hr]
      have hq'm := hmem q' (by tauto)
      have hqm := hmem q hxz
      exact hq' (Finset.card_le_one.1 hwt q' hq'm q hqm)
    have hxq : (x q, z q) = Q q := by
      rcases hax q with h | h
      · exfalso; rcases hxz with h' | h' <;> simp_all [Prod.ext_iff]
      · exact h
    have ex : x = Pi.single q (Q q).1 := by
      funext r; by_cases hr : r = q
      · subst hr; rw [Pi.single_eq_same]; exact congrArg Prod.fst hxq
      · rw [Pi.single_eq_of_ne hr]; exact (hzero r hr).1
    have ez : z = Pi.single q (Q q).2 := by
      funext r; by_cases hr : r = q
      · subst hr; rw [Pi.single_eq_same]; exact congrArg Prod.snd hxq
      · rw [Pi.single_eq_of_ne hr]; exact (hzero r hr).2
    have hwq : w = (Complex.I ^ k) • Qs Q q := by rw [hwe, ex, ez]; rfl
    have hg := good_key F hC (good_pd F h91 hw)
    have hwu : w * wᴴ = 1 := pauli_mul_ct (pd_isPauli F hw)
    have hwu' : wᴴ * w = 1 := mul_eq_one_comm.mp hwu
    obtain ⟨σ, hσ, hσe⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ gcomm C w = σ • 1 := by
      rcases hg with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
    -- `C w = σ w C`
    have h1 : C * w = σ • (w * C) := by
      have := conj_of_gcomm hwu hσe
      calc C * w = C * w * Cᴴ * C := by rw [Matrix.mul_assoc _ Cᴴ C, hCu', Matrix.mul_one]
        _ = σ • (w * C) := by rw [this, Matrix.smul_mul]
    -- hence `w C wᴴ = σ C`
    have h2 : w * C * wᴴ = σ • C := by
      have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      calc w * C * wᴴ = σ • (σ • (w * C)) * wᴴ := by rw [smul_smul, hσσ, one_smul]
        _ = σ • (C * w) * wᴴ := by rw [← h1]
        _ = σ • C := by rw [Matrix.smul_mul, Matrix.mul_assoc, hwu, Matrix.mul_one]
    refine ⟨σ, hσ, ?_⟩
    rw [hwq] at h2
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      I_pow_star_mul, one_smul] at h2
    exact h2
  · -- untouched qubit: the dressing `[Q_q, C]` is a scalar
    simp only [not_exists, not_and, not_or, not_not] at ht
    set R := Qs Q q with hRdef
    have hRp : IsPauli R := Qs_pauli Q q
    have hRu : R * Rᴴ = 1 := pauli_mul_ct hRp
    have hRu' : Rᴴ * R = 1 := mul_eq_one_comm.mp hRu
    have hDpd : gcomm R C ∈ pauliDressings F := ⟨q, (Q q).1, (Q q).2, C, hC, rfl⟩
    obtain ⟨k, x, z, hD⟩ := pd_isPauli F hDpd
    have hxz0 : ∀ r, x r = 0 ∧ z r = 0 := by
      intro r
      by_contra hne
      have hne' : x r ≠ 0 ∨ z r ≠ 0 := by tauto
      have hax := hQ.2 _ hDpd _ x z (I_pow_ne k) hD
      have hrq : r ≠ q := by
        intro hrq; subst hrq
        obtain ⟨h1, h2⟩ := ht _ hDpd k x z hD
        rcases hne' with h | h <;> contradiction
      have hxr : (x r, z r) = Q r := by
        rcases hax r with h | h
        · exfalso; rcases hne' with h' | h' <;> simp_all [Prod.ext_iff]
        · exact h
      -- an error on qubit `r` anticommuting with `Q_r`
      obtain ⟨a', b', hab⟩ : ∃ a' b' : ZMod 2, z r * a' ≠ b' * x r := by
        have hQr := hQ.1 r
        rw [← hxr] at hQr
        revert hQr
        generalize x r = p1; generalize z r = p2
        intro hQr
        rcases zmod2_cases p1 with rfl | rfl <;> rcases zmod2_cases p2 with rfl | rfl
        · exact absurd rfl hQr
        · exact ⟨1, 0, by decide⟩
        · exact ⟨0, 1, by decide⟩
        · exact ⟨0, 1, by decide⟩
      set E := singlePauli r a' b' with hEdef
      have hEp : IsPauli E := isPauli_single _ _ _
      have hEu : E * Eᴴ = 1 := pauli_mul_ct hEp
      have hDEpd : gcomm E C ∈ pauliDressings F := ⟨r, a', b', C, hC, rfl⟩
      obtain ⟨k', x', z', hDE⟩ := pd_isPauli F hDEpd
      obtain ⟨hx'q, hz'q⟩ := ht _ hDEpd k' x' z' hDE
      -- (i) `R E = E R`
      have hRE : R * E = E * R := by
        rw [hRdef, hEdef]; unfold Qs singlePauli
        rw [pXZ_comm_iff]
        simp [dotProduct_single, Pi.single_apply, Ne.symm hrq, hrq]
      -- (ii) `R` commutes with `[E, C]`
      have hRDE : R * gcomm E C * Rᴴ = gcomm E C := by
        have hc : R * gcomm E C = gcomm E C * R := by
          rw [hDE, hRdef]; unfold Qs singlePauli
          rw [Matrix.mul_smul, Matrix.smul_mul, (pXZ_comm_iff _ _ _ _).2]
          simp [dotProduct_single, single_dotProduct, hx'q, hz'q]
        rw [hc, Matrix.mul_assoc, hRu, Matrix.mul_one]
      -- (iii) `E` anticommutes with `[R, C]`
      have hED : E * gcomm R C * Eᴴ = -gcomm R C := by
        have hc : E * gcomm R C = -(gcomm R C * E) := by
          rw [hD, hEdef]; unfold singlePauli
          rw [Matrix.mul_smul, Matrix.smul_mul, pXZ_anti_of, smul_neg]
          simpa [dotProduct_single, single_dotProduct, mul_comm] using hab.symm
        rw [hc, Matrix.neg_mul, Matrix.mul_assoc, hEu, Matrix.mul_one]
      -- (iv) the two dressings commute
      have hcomm := h91 _ hDpd _ hDEpd
      have c1 : R * C * Rᴴ = gcomm R C * C := by
        rw [show gcomm R C * C = R * C * Rᴴ * Cᴴ * C from rfl, Matrix.mul_assoc _ Cᴴ C, hCu',
          Matrix.mul_one]
      have c2 : E * C * Eᴴ = gcomm E C * C := by
        rw [show gcomm E C * C = E * C * Eᴴ * Cᴴ * C from rfl, Matrix.mul_assoc _ Cᴴ C, hCu',
          Matrix.mul_one]
      have hL : (R * E) * C * (R * E)ᴴ = gcomm E C * (gcomm R C * C) := by
        calc (R * E) * C * (R * E)ᴴ = R * (E * C * Eᴴ) * Rᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (R * gcomm E C * Rᴴ) * (R * C * Rᴴ) := by
              rw [c2]; simp only [Matrix.mul_assoc]; rw [mcl' hRu']
          _ = gcomm E C * (gcomm R C * C) := by rw [hRDE, c1]
      have hR' : (E * R) * C * (E * R)ᴴ = -(gcomm R C * (gcomm E C * C)) := by
        calc (E * R) * C * (E * R)ᴴ = E * (R * C * Rᴴ) * Eᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (E * gcomm R C * Eᴴ) * (E * C * Eᴴ) := by
              rw [c1]; simp only [Matrix.mul_assoc]; rw [mcl' (mul_eq_one_comm.mp hEu)]
          _ = -(gcomm R C * (gcomm E C * C)) := by rw [hED, c2, Matrix.neg_mul]
      rw [hRE] at hL
      rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm.eq] at hR'
      -- `X = -X` with `X` unitary
      have hXu : (gcomm E C * gcomm R C * C) * (gcomm E C * gcomm R C * C)ᴴ = 1 := by
        have u1 := pauli_mul_ct (pd_isPauli F hDpd)
        have u2 := pauli_mul_ct (pd_isPauli F hDEpd)
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [mcl hCu, mcl u1, u2]
      have hX0 : gcomm E C * gcomm R C * C = 0 := by
        have h2 : (2 : ℂ) • (gcomm E C * gcomm R C * C) = 0 := by
          rw [two_smul]; nth_rewrite 1 [hR']; simp [Matrix.mul_assoc]
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      exact unit_ne_zero hXu hX0
    have hx0 : x = 0 := funext fun r => (hxz0 r).1
    have hz0 : z = 0 := funext fun r => (hxz0 r).2
    have hD1 : gcomm R C = (Complex.I ^ k) • 1 := by
      rw [hD, hx0, hz0]; unfold pauliXZ; rw [pX_zero, pZ_zero, Matrix.one_mul]
    have hc := conj_of_gcomm hCu hD1
    exact ⟨_, sq_one_of_conj hRp hCu hc, hc⟩

end K

end X41

namespace X41
open B1P

variable {n : ℕ}

lemma zsign_zero : zsign 0 = 1 := by simp [zsign]

lemma zsign_one : zsign 1 = -1 := by simp [zsign]

lemma zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [add_zero, zsign_zero, mul_one]
  · rw [zero_add, zsign_zero, one_mul]
  · rw [add_zero, zsign_zero, mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, zsign_zero, zsign_one]; norm_num

lemma zsign_cases (a : ZMod 2) : zsign a = 1 ∨ zsign a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · left; exact zsign_zero
  · right; exact zsign_one

lemma zsign_sq (a : ZMod 2) : zsign a * zsign a = 1 := by
  rcases zsign_cases a with h | h <;> rw [h] <;> norm_num

lemma zsign_inj {a b : ZMod 2} (h : zsign a = zsign b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [zsign_zero, zsign_one] at h; norm_num at h
  · rw [zsign_zero, zsign_one] at h; norm_num at h
  · rfl

/-- `w` is the dressing-anticommutation support of `X`. -/
abbrev HS (Q : Fin n → ZMod 2 × ZMod 2) (X : Op n) (w : Fin n → ZMod 2) : Prop :=
  IsDressingSupport Q X w

lemma HS_mul {Q : Fin n → ZMod 2 × ZMod 2} {X Y : Op n} {w w' : Fin n → ZMod 2}
    (hX : HS Q X w) (hY : HS Q Y w') : HS Q (X * Y) (w + w') := by
  intro c
  have hs : (∑ q, c q * (w + w') q) = (∑ q, c q * w q) + ∑ q, c q * w' q := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun q _ => ?_); simp [mul_add]
  rw [hs, zsign_add, ← Matrix.mul_assoc, hX c, Matrix.smul_mul, Matrix.mul_assoc, hY c,
    Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]

lemma HS_smul {Q : Fin n → ZMod 2 × ZMod 2} {X : Op n} {w : Fin n → ZMod 2} (hX : HS Q X w)
    (a : ℂ) : HS Q (a • X) w := by
  intro c
  rw [Matrix.mul_smul, hX c, Matrix.smul_mul, smul_comm]

lemma HS_QD {Q : Fin n → ZMod 2 × ZMod 2} {Y : Op n} (hY : QD Q Y) : HS Q Y 0 := by
  obtain ⟨μ, d, rfl⟩ := hY
  intro c
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [zsign_zero, one_smul, Matrix.mul_smul, Matrix.smul_mul, Qop_comm]

lemma HS_one (Q : Fin n → ZMod 2 × ZMod 2) : HS Q (1 : Op n) 0 := HS_QD (QD_one Q)

lemma HS_unique {Q : Fin n → ZMod 2 × ZMod 2} {X : Op n} {w w' : Fin n → ZMod 2}
    (hu : X * Xᴴ = 1) (h1 : HS Q X w) (h2 : HS Q X w') : w = w' := by
  funext q
  have e := (h1 (Pi.single q 1)).symm.trans (h2 (Pi.single q 1))
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at e
  have hA : (X * Qop Q (Pi.single q 1)) * (X * Qop Q (Pi.single q 1))ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Qop Q _), Qop_unitary,
      Matrix.one_mul, hu]
  exact zsign_inj (smul_cancel_unitary hA e)

lemma HS_ct {Q : Fin n → ZMod 2 × ZMod 2} {X : Op n} {w : Fin n → ZMod 2} (hu : X * Xᴴ = 1)
    (h : HS Q X w) : HS Q Xᴴ w := by
  have hu' : Xᴴ * X = 1 := mul_eq_one_comm.mp hu
  intro c
  have e := h c
  set s := zsign (∑ q, c q * w q)
  have hs : s * s = 1 := zsign_sq _
  calc Qop Q c * Xᴴ = s • (s • (Xᴴ * (X * Qop Q c) * Xᴴ)) := by
        rw [smul_smul, hs, one_smul, ← Matrix.mul_assoc, hu', Matrix.one_mul]
    _ = s • (Xᴴ * (Qop Q c * X) * Xᴴ) := by rw [e, Matrix.mul_smul, Matrix.smul_mul]
    _ = s • (Xᴴ * Qop Q c) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ X, hu, Matrix.mul_one]

lemma Qop_single (Q : Fin n → ZMod 2 × ZMod 2) (q : Fin n) :
    Qop Q (Pi.single q 1) = (Complex.I ^ (∑ r, ((Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) r *
      (Q r).1 * (Q r).2).val)) • Qs Q q := by
  rw [Qop_def]; congr 1
  unfold Qs singlePauli; congr 1 <;> funext r <;> by_cases hr : r = q <;> simp [hr, Pi.single_apply]

lemma QD_of_HS0 {Q : Fin n → ZMod 2 × ZMod 2} (hQ : ∀ q, Q q ≠ 0) {X : Op n}
    (hP : IsPauliUpToPhase X) (h : HS Q X 0) : QD Q X := by
  obtain ⟨c, x, z, -, rfl⟩ := hP
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; exact ⟨0, 0, by rw [zero_smul]⟩
  apply QD_of_comm Q hQ c x z
  intro q
  have e := h (Pi.single q 1)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at e
  rw [zsign_zero, one_smul, Qop_single] at e
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at e
  rw [mul_comm c] at e
  exact (smul_right_injective _ (mul_ne_zero (I_pow_ne _) hc) e).symm

lemma conj_QD_of_HS {Q : Fin n → ZMod 2 × ZMod 2} {X Y : Op n} {w : Fin n → ZMod 2}
    (hX : HS Q X w) (hY : QD Q Y) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ X * Y = s • (Y * X) := by
  obtain ⟨μ, d, rfl⟩ := hY
  set s := zsign (∑ q, d q * w q)
  refine ⟨s, zsign_cases _, ?_⟩
  have e := hX d
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  congr 1
  rw [e, smul_smul, zsign_sq, one_smul]

/-- `orderedProd` over an arbitrary list of indices. -/
def lprod (G : Fin n → Op n) (m : Fin n → ZMod 2) (l : List (Fin n)) : Op n :=
  (l.map (fun j => if m j = 1 then G j else 1)).prod

lemma orderedProd_eq (G : Fin n → Op n) (m : Fin n → ZMod 2) :
    orderedProd G m = lprod G m (List.finRange n) := rfl

lemma lprod_cons (G : Fin n → Op n) (m : Fin n → ZMod 2) (j : Fin n) (l : List (Fin n)) :
    lprod G m (j :: l) = (if m j = 1 then G j else 1) * lprod G m l := by
  simp [lprod]

lemma lprod_nil (G : Fin n → Op n) (m : Fin n → ZMod 2) : lprod G m [] = 1 := by simp [lprod]

lemma lprod_not_mem (G : Fin n → Op n) (m : Fin n → ZMod 2) (i : Fin n) (l : List (Fin n))
    (hi : i ∉ l) : lprod G (m + Pi.single i 1) l = lprod G m l := by
  unfold lprod
  congr 1
  refine List.map_congr_left (fun j hj => ?_)
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Pi.single_apply, hji]

lemma HS_lprod {Q : Fin n → ZMod 2 × ZMod 2} {G : Fin n → Op n} {v : Fin n → Fin n → ZMod 2}
    (hv : ∀ j, HS Q (G j) (v j)) (m : Fin n → ZMod 2) :
    ∀ l : List (Fin n), HS Q (lprod G m l) ((l.map (fun j => m j • v j)).sum) := by
  intro l
  induction l with
  | nil => rw [lprod_nil]; simpa using HS_one Q
  | cons j l ih =>
    rw [lprod_cons, List.map_cons, List.sum_cons]
    apply HS_mul _ ih
    rcases zmod2_cases (m j) with h | h
    · rw [h, if_neg (by decide), zero_smul]; exact HS_one Q
    · rw [h, if_pos rfl, one_smul]; exact hv j

lemma HS_orderedProd {Q : Fin n → ZMod 2 × ZMod 2} {G : Fin n → Op n} {v : Fin n → Fin n → ZMod 2}
    (hv : ∀ j, HS Q (G j) (v j)) (m : Fin n → ZMod 2) :
    HS Q (orderedProd G m) (∑ j, m j • v j) := by
  have := HS_lprod hv m (List.finRange n)
  rw [orderedProd_eq]
  convert this using 1
  rw [Fin.sum_univ_def]

end X41

namespace CX
open B1P X41

noncomputable section

abbrev V3 := Fin 3 → ZMod 2

def e (q : Fin 3) : V3 := Pi.single q 1

def cz (b : V3) : ℂ := sg (b 1 * b 2)
def CZ : Op 3 := Matrix.diagonal cz

def X0 : Op 3 := pauliXZ (e 0) 0
def X1 : Op 3 := pauliXZ (e 1) 0
def Z1 : Op 3 := pauliXZ 0 (e 1)
def Z2 : Op 3 := pauliXZ 0 (e 2)

lemma two_z : (2 : ZMod 2) = 0 := rfl

lemma e_apply (q r : Fin 3) : e q r = if r = q then 1 else 0 := by
  unfold e; rw [Pi.single_apply]

lemma dot_e (q : Fin 3) (b : V3) : e q ⬝ᵥ b = b q := by
  unfold e; rw [single_dotProduct, one_mul]

lemma dot_e' (q : Fin 3) (b : V3) : b ⬝ᵥ e q = b q := by
  unfold e; rw [dotProduct_single, mul_one]

lemma cz_conj (x z : V3) :
    CZ * pauliXZ x z * CZ = sg (x 1 * x 2) • pauliXZ x (z + x 2 • e 1 + x 1 • e 2) := by
  ext b' b
  simp only [CZ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, pXZ_apply]
  by_cases h : b' = b + x
  · rw [if_pos h, if_pos h, h]
    simp only [cz, ← sg_add, add_dotProduct, smul_dotProduct, dot_e, smul_eq_mul]
    congr 1
    simp only [Pi.add_apply]
    linear_combination (b 1 * b 2) * two_z
  · rw [if_neg h, if_neg h]; ring

lemma cz_sq (b : V3) : cz b * cz b = 1 := by
  unfold cz; rcases sg_cases (b 1 * b 2) with h | h <;> rw [h] <;> norm_num

lemma CZ_sq : CZ * CZ = 1 := by
  rw [CZ, Matrix.diagonal_mul_diagonal]
  rw [show (fun i => cz i * cz i) = fun _ => (1 : ℂ) from funext cz_sq, Matrix.diagonal_one]

lemma CZ_herm : CZᴴ = CZ := by
  rw [CZ, Matrix.diagonal_conjTranspose]
  congr 1; funext b; unfold cz; exact star_sg _

lemma pXZ_zero_left (c : V3) : pauliXZ 0 c = Matrix.diagonal (fun b => sg (c ⬝ᵥ b)) := by
  unfold pauliXZ; rw [pX_zero, Matrix.one_mul, pZ_eq]

lemma CZ_comm_Z (c : V3) : CZ * pauliXZ 0 c = pauliXZ 0 c * CZ := by
  rw [pXZ_zero_left, CZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext b; ring

lemma e_vals : e 0 0 = 1 ∧ e 0 1 = 0 ∧ e 0 2 = 0 ∧ e 1 0 = 0 ∧ e 1 1 = 1 ∧ e 1 2 = 0 ∧
    e 2 0 = 0 ∧ e 2 1 = 0 ∧ e 2 2 = 1 := by
  simp [e_apply]

lemma CZ_X0 : CZ * X0 * CZ = X0 := by
  rw [X0, cz_conj]
  obtain ⟨h00, h01, h02, -⟩ := e_vals
  rw [h01, h02]; simp [sg_zero]

lemma CZ_X1 : CZ * X1 * CZ = pauliXZ (e 1) (e 2) := by
  rw [X1, cz_conj]
  obtain ⟨-, -, -, h10, h11, h12, -⟩ := e_vals
  rw [h11, h12]; simp [sg_zero]

lemma X0_sq : X0 * X0 = 1 := by
  rw [X0, pXZ_sq]; simp [sg_zero]

lemma Z1_sq : Z1 * Z1 = 1 := by
  rw [Z1, pXZ_sq]; simp [sg_zero]

lemma X0_herm : X0ᴴ = X0 := by rw [X0, pXZ_ct]; simp [sg_zero]
lemma X1_herm : X1ᴴ = X1 := by rw [X1, pXZ_ct]; simp [sg_zero]
lemma Z1_herm : Z1ᴴ = Z1 := by rw [Z1, pXZ_ct]; simp [sg_zero]

lemma X0_Z1 : X0 * Z1 = Z1 * X0 := by
  rw [X0, Z1, pXZ_comm_iff]; simp [dot_e, dot_e', e_vals]

end

end CX

namespace CY
open B1P X41 CX

noncomputable section

lemma add_self_v (x : V3) : x + x = 0 := add_self_fn x

lemma pXZ00 : pauliXZ (0 : V3) 0 = 1 := by
  unfold pauliXZ; rw [pX_zero, pZ_zero, Matrix.one_mul]

lemma pXZ_mulVec (x z : V3) (v : Vec 3) (b' : V3) :
    (pauliXZ x z *ᵥ v) b' = sg (z ⬝ᵥ (b' + x)) * v (b' + x) := by
  simp only [Matrix.mulVec, dotProduct, pXZ_apply]
  rw [Finset.sum_eq_single (b' + x)]
  · rw [if_pos (by rw [add_assoc, add_self_v, add_zero])]
  · intro b _ hb
    rw [if_neg]; · ring
    intro h; apply hb; rw [h, add_assoc, add_self_v, add_zero]
  · simp

lemma e_add (q : Fin 3) (x : V3) : e q + x + e q = x := by
  rw [add_comm (e q) x, add_assoc, add_self_v, add_zero]

lemma e_dot_e (q : Fin 3) : e q ⬝ᵥ e q = 1 := by rw [dot_e, e_apply, if_pos rfl]

def Xq (q : Fin 3) : Op 3 := pauliXZ (e q) 0
def Zq (q : Fin 3) : Op 3 := pauliXZ 0 (e q)
def XZq (q : Fin 3) : Op 3 := pauliXZ (e q) (e q)

def c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma c2_sq : c2 * c2 = 1 / 2 := by
  unfold c2
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

lemma star_c2 : star c2 = c2 := by
  unfold c2; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- `H_XY = (X + Y)/√2` on qubit `q`, with `Y = i X Z`. -/
def H (q : Fin 3) : Op 3 := c2 • (Xq q + Complex.I • XZq q)

lemma p1 (q : Fin 3) (x z : V3) : Xq q * pauliXZ x z * Xq q = sg (z q) • pauliXZ x z := by
  unfold Xq
  rw [pXZ_mul, Matrix.smul_mul, pXZ_mul, smul_smul, zero_dotProduct, sg_zero, one_mul, zero_add,
    add_zero, e_add, dot_e']

lemma p2 (q : Fin 3) (x z : V3) : Xq q * pauliXZ x z * XZq q = sg (z q) • pauliXZ x (z + e q) := by
  unfold Xq XZq
  rw [pXZ_mul, Matrix.smul_mul, pXZ_mul, smul_smul, zero_dotProduct, sg_zero, one_mul, zero_add,
    e_add, dot_e']

lemma p3 (q : Fin 3) (x z : V3) :
    XZq q * pauliXZ x z * Xq q = (sg (x q) * sg (z q + 1)) • pauliXZ x (z + e q) := by
  unfold Xq XZq
  rw [pXZ_mul, Matrix.smul_mul, pXZ_mul, smul_smul, e_add, dot_e, add_dotProduct, e_dot_e, dot_e',
    add_zero, add_comm (e q) z, add_comm (1 : ZMod 2)]

lemma p4 (q : Fin 3) (x z : V3) :
    XZq q * pauliXZ x z * XZq q = (sg (x q) * sg (z q + 1)) • pauliXZ x z := by
  unfold XZq
  rw [pXZ_mul, Matrix.smul_mul, pXZ_mul, smul_smul, e_add, e_add, dot_e, add_dotProduct, e_dot_e,
    dot_e', add_comm (1 : ZMod 2)]

lemma H_conj (q : Fin 3) (x z : V3) :
    H q * pauliXZ x z * H q =
      sg (z q) • (if x q = 0 then pauliXZ x z else Complex.I • pauliXZ x (z + e q)) := by
  unfold H
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  rw [p1, p2, p3, p4, sg_add, sg_one]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e1 : c2 * c2 = 1 / 2 := c2_sq
  have e2 : c2 * (c2 * Complex.I) = Complex.I / 2 := by rw [← mul_assoc, c2_sq]; ring
  have e3 : c2 * Complex.I * c2 = Complex.I / 2 := by
    rw [mul_comm c2 Complex.I, mul_assoc, c2_sq]; ring
  have e4 : c2 * Complex.I * (c2 * Complex.I) = -1 / 2 := by
    have : c2 * Complex.I * (c2 * Complex.I) = (c2 * c2) * (Complex.I * Complex.I) := by ring
    rw [this, c2_sq, hI]; ring
  rw [e1, e2, e3, e4]
  rcases zmod2_cases (x q) with h | h
  · rw [if_pos h, h, sg_zero]
    module
  · rw [if_neg (by rw [h]; decide), h, sg_one]
    module

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

lemma Xq_herm (q : Fin 3) : (Xq q)ᴴ = Xq q := by rw [Xq, pXZ_ct]; simp [sg_zero]
lemma Zq_herm (q : Fin 3) : (Zq q)ᴴ = Zq q := by rw [Zq, pXZ_ct]; simp [sg_zero]

lemma XZq_ct (q : Fin 3) : (XZq q)ᴴ = -XZq q := by
  rw [XZq, pXZ_ct, e_dot_e, sg_one, neg_one_smul]

lemma H_herm (q : Fin 3) : (H q)ᴴ = H q := by
  unfold H
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_c2,
    Xq_herm, XZq_ct, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

lemma H_sq (q : Fin 3) : H q * H q = 1 := by
  have h := H_conj q 0 0
  rw [Pi.zero_apply, if_pos rfl, sg_zero, one_smul, pXZ00, Matrix.mul_one] at h
  exact h

lemma H_comm_P (q : Fin 3) (x z : V3) (hx : x q = 0) :
    H q * pauliXZ x z = sg (z q) • (pauliXZ x z * H q) := by
  have h := H_conj q x z
  rw [if_pos hx] at h
  calc H q * pauliXZ x z = H q * pauliXZ x z * (H q * H q) := by rw [H_sq, Matrix.mul_one]
    _ = (H q * pauliXZ x z * H q) * H q := by simp only [Matrix.mul_assoc]
    _ = sg (z q) • (pauliXZ x z * H q) := by rw [h, Matrix.smul_mul]

lemma H_comm_of (q : Fin 3) (x z : V3) (hx : x q = 0) (hz : z q = 0) :
    H q * pauliXZ x z = pauliXZ x z * H q := by
  rw [H_comm_P q x z hx, hz, sg_zero, one_smul]

lemma H_comm_H (q r : Fin 3) (h : q ≠ r) : H q * H r = H r * H q := by
  have h1 : (e r) q = 0 := by rw [e_apply, if_neg h]
  have hX : H q * Xq r = Xq r * H q := H_comm_of q (e r) 0 h1 rfl
  have hXZ : H q * XZq r = XZq r * H q := H_comm_of q (e r) (e r) h1 h1
  have hr : H r = c2 • (Xq r + Complex.I • XZq r) := rfl
  rw [hr, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, hX, hXZ, Matrix.smul_mul,
    Matrix.add_mul, Matrix.smul_mul]

lemma H_isClifford (q : Fin 3) : IsClifford (H q) := by
  intro P hP
  obtain ⟨k, x, z, rfl⟩ := hP
  rw [H_herm, Matrix.mul_smul, Matrix.smul_mul, H_conj]
  obtain ⟨t, ht⟩ := sg_eq_I_pow (z q)
  split_ifs
  · exact ⟨k + t, x, z, by rw [ht, smul_smul, pow_add]⟩
  · exact ⟨k + t + 1, x, z + e q, by rw [ht, smul_smul, smul_smul, pow_add, pow_add, pow_one]⟩

lemma H_entry (q : Fin 3) : H q (e q) 0 = c2 * (1 + Complex.I) := by
  unfold H Xq XZq
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, pXZ_apply, pXZ_apply, zero_add,
    if_pos rfl, dotProduct_zero, dotProduct_zero, sg_zero]
  simp

lemma H_not_pauli (q : Fin 3) : ¬ IsPauli (H q) := by
  rintro ⟨k, x, z, h⟩
  have h1 := H_entry q
  rw [h, Matrix.smul_apply, pXZ_apply, zero_add, dotProduct_zero, sg_zero, smul_eq_mul] at h1
  have hsq : (c2 * (1 + Complex.I)) ^ 2 = Complex.I := by
    have : (c2 * (1 + Complex.I)) ^ 2 = (c2 * c2) * (2 * Complex.I + (1 + Complex.I * Complex.I)) := by
      ring
    rw [this, c2_sq, Complex.I_mul_I]; ring
  rw [← h1] at hsq
  split_ifs at hsq with hx
  · rw [mul_one, ← pow_mul, mul_comm, pow_mul, Complex.I_sq] at hsq
    rcases neg_one_pow_eq_or ℂ k with h2 | h2 <;> rw [h2] at hsq <;>
      simp [Complex.ext_iff] at hsq
  · rw [mul_zero, sq, mul_zero] at hsq
    exact Complex.I_ne_zero hsq.symm

lemma H_supp (q : Fin 3) : SupportedOn (H q) {q, q} := by
  intro r hr a b
  have hrq : r ≠ q := by simpa using hr
  have h1 : (Pi.single r a : V3) q = 0 := by rw [Pi.single_apply, if_neg hrq.symm]
  have h2 : (Pi.single r b : V3) q = 0 := by rw [Pi.single_apply, if_neg hrq.symm]
  exact H_comm_of q _ _ h1 h2

lemma H_mulVec (q : Fin 3) (v : Vec 3) (b : V3) :
    (H q *ᵥ v) b = c2 * (1 - Complex.I * sg (b q)) * v (b + e q) := by
  unfold H Xq XZq
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply,
    Pi.smul_apply, pXZ_mulVec, pXZ_mulVec, zero_dotProduct, sg_zero, dot_e, Pi.add_apply,
    e_apply, if_pos rfl, sg_add, sg_one]
  simp only [smul_eq_mul]; ring

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

lemma isPauli_pXZ (x z : V3) : IsPauli (pauliXZ x z) := ⟨0, x, z, by simp⟩

lemma single_supp (q : Fin 3) (x : V3) (hx : ∀ r, r ≠ q → x r = 0) :
    SupportedOn (pauliXZ x 0) {q} := by
  intro r hr a b
  have hrq : r ≠ q := by simpa using hr
  show pauliXZ x 0 * pauliXZ (Pi.single r a) (Pi.single r b) =
    pauliXZ (Pi.single r a) (Pi.single r b) * pauliXZ x 0
  rw [pXZ_comm_iff, zero_dotProduct, single_dotProduct, hx r hrq, mul_zero]

def G0 : Op 3 := H 0 * H 1 * Xq 2
def G1 : Op 3 := Xq 0 * Xq 1
def gens : Fin 3 → Op 3 := ![G0, G1, 1]
def facs : Fin 3 → List (Op 3) := ![[H 0, H 1, Xq 2], [Xq 0, Xq 1], []]

def F : FactoredGens 3 where
  gen := gens
  factors := facs
  gen_eq := by
    intro j; fin_cases j <;> simp [gens, facs, G0, G1, Matrix.mul_assoc]
  factor_spec := by
    intro j U hU
    fin_cases j <;> simp [facs] at hU
    · rcases hU with h | h | h <;> subst h
      · right; exact ⟨H_isClifford 0, H_not_pauli 0, 0, 0, H_supp 0⟩
      · right; exact ⟨H_isClifford 1, H_not_pauli 1, 1, 1, H_supp 1⟩
      · left; exact ⟨isPauli_pXZ _ _, 2, single_supp 2 _ (fun r hr => by simp [e_apply, hr])⟩
    · rcases hU with h | h <;> subst h
      · left; exact ⟨isPauli_pXZ _ _, 0, single_supp 0 _ (fun r hr => by simp [e_apply, hr])⟩
      · left; exact ⟨isPauli_pXZ _ _, 1, single_supp 1 _ (fun r hr => by simp [e_apply, hr])⟩

lemma factor_cases {U : Op 3} (hU : U ∈ factorSet F) :
    U = H 0 ∨ U = H 1 ∨ U = Xq 2 ∨ U = Xq 0 ∨ U = Xq 1 := by
  obtain ⟨j, hj⟩ := hU
  change U ∈ facs j at hj
  fin_cases j <;> simp [facs] at hj
  · rcases hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hj with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma LC_cases {C : Op 3} (hC : C ∈ LC F) : C = H 0 ∨ C = H 1 := by
  obtain ⟨hf, hnp⟩ := hC
  rcases factor_cases hf with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  all_goals exact absurd (h ▸ isPauli_pXZ _ _) hnp

lemma H_LC (q : Fin 3) (hq : q = 0 ∨ q = 1) : H q ∈ LC F := by
  refine ⟨⟨0, ?_⟩, H_not_pauli q⟩
  show H q ∈ facs 0
  rcases hq with rfl | rfl <;> simp [facs]

lemma err_cases {E : Op 3} (hE : E ∈ dataErrors F) :
    (∃ q a b, E = singlePauli q a b) ∨ E = H 0 ∨ E = H 1 := by
  rcases hE with h | h
  · exact Or.inl h
  · exact Or.inr (LC_cases h)

/-- The possible dressings: `±1` and `±i Z_q` for `q ∈ {0, 1}`. -/
def DR (D : Op 3) : Prop :=
  (∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D = s • (1 : Op 3)) ∨
    (∃ (s : ℂ) (q : Fin 3), (s = 1 ∨ s = -1) ∧ (q = 0 ∨ q = 1) ∧ D = (s * Complex.I) • Zq q)

lemma sg_sq (a : ZMod 2) : sg a * sg a = 1 := by
  rcases sg_cases a with h | h <;> rw [h] <;> norm_num

lemma gcomm_P_H (x z : V3) (q : Fin 3) :
    gcomm (pauliXZ x z) (H q) =
      sg (z q) • (if x q = 0 then (1 : Op 3) else Complex.I • Zq q) := by
  unfold gcomm
  rw [H_herm, pXZ_ct]
  have h1 : pauliXZ x z * H q * (sg (z ⬝ᵥ x) • pauliXZ x z) * H q =
      sg (z ⬝ᵥ x) • (pauliXZ x z * (H q * pauliXZ x z * H q)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, H_conj]
  split_ifs with hx
  · rw [Matrix.mul_smul, pXZ_sq, smul_smul, smul_smul]
    congr 1
    linear_combination (sg (z q)) * sg_sq (z ⬝ᵥ x)
  · rw [Matrix.mul_smul, Matrix.mul_smul, pXZ_mul, add_self_v, ← add_assoc, add_self_v, zero_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    unfold Zq
    congr 1
    linear_combination (sg (z q) * Complex.I) * sg_sq (z ⬝ᵥ x)

lemma gcomm_P_P (x z y w : V3) : ∃ t : ZMod 2, gcomm (pauliXZ x z) (pauliXZ y w) = sg t • (1 : Op 3) := by
  unfold gcomm
  rw [pXZ_ct, pXZ_ct]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pXZ_mul]
  have hx : x + y + x + y = 0 := by
    rw [show x + y + x + y = (x + x) + (y + y) by abel, add_self_v, add_self_v, add_zero]
  have hz : z + w + z + w = 0 := by
    rw [show z + w + z + w = (z + z) + (w + w) by abel, add_self_v, add_self_v, add_zero]
  rw [hx, hz, pXZ00]
  refine ⟨z ⬝ᵥ x + w ⬝ᵥ y + z ⬝ᵥ y + (z + w) ⬝ᵥ x + (z + w + z) ⬝ᵥ y, ?_⟩
  simp only [sg_add]
  congr 1
  ring

lemma DR_of_sg (t : ZMod 2) : DR (sg t • (1 : Op 3)) :=
  Or.inl ⟨sg t, sg_cases t, rfl⟩

lemma gcomm_H_X (q r : Fin 3) : gcomm (H q) (Xq r) = if r = q then (-Complex.I) • Zq q else 1 := by
  unfold gcomm
  rw [H_herm, Xq_herm]
  have h := H_conj q (e r) 0
  rw [Pi.zero_apply, sg_zero, one_smul] at h
  unfold Xq at *
  rw [h]
  split_ifs with h1 h2 h2
  · exfalso; subst h2; rw [e_apply, if_pos rfl] at h1; exact one_ne_zero h1
  · rw [pXZ_sq, zero_dotProduct, sg_zero, one_smul]
  · subst h2
    rw [Matrix.smul_mul, pXZ_mul, add_self_v, zero_add, add_zero, e_dot_e, sg_one, smul_smul]
    unfold Zq; congr 1; ring
  · exfalso; apply h1; rw [e_apply, if_neg (fun h => h2 h.symm)]

lemma gcomm_H_H (q r : Fin 3) : gcomm (H q) (H r) = 1 := by
  unfold gcomm
  rw [H_herm, H_herm]
  by_cases h : q = r
  · subst h
    rw [H_sq, Matrix.one_mul, H_sq]
  · rw [H_comm_H q r h]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (H q) (H q), H_sq, Matrix.one_mul, H_sq]

lemma dress_DR {D : Op 3} (hD : D ∈ dressings F) : DR D := by
  rcases hD with ⟨E, hE, U, hU, rfl⟩ | ⟨C, hC, rfl⟩
  · rcases err_cases hE with ⟨q, a, b, rfl⟩ | rfl | rfl
    · rcases factor_cases hU with rfl | rfl | rfl | rfl | rfl
      · show DR (gcomm (pauliXZ (Pi.single q a) (Pi.single q b)) (H 0))
        rw [gcomm_P_H]
        split_ifs
        · exact DR_of_sg _
        · exact Or.inr ⟨_, 0, sg_cases _, Or.inl rfl, by rw [smul_smul]⟩
      · show DR (gcomm (pauliXZ (Pi.single q a) (Pi.single q b)) (H 1))
        rw [gcomm_P_H]
        split_ifs
        · exact DR_of_sg _
        · exact Or.inr ⟨_, 1, sg_cases _, Or.inr rfl, by rw [smul_smul]⟩
      all_goals
        obtain ⟨t, ht⟩ := gcomm_P_P (Pi.single q a) (Pi.single q b) _ _
        exact ht ▸ DR_of_sg t
    · rcases factor_cases hU with rfl | rfl | rfl | rfl | rfl
      · rw [gcomm_H_H]; exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
      · rw [gcomm_H_H]; exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
      all_goals
        rw [gcomm_H_X]; split_ifs
        · exact Or.inr ⟨-1, 0, Or.inr rfl, Or.inl rfl, by rw [neg_one_mul]⟩
        · exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
    · rcases factor_cases hU with rfl | rfl | rfl | rfl | rfl
      · rw [gcomm_H_H]; exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
      · rw [gcomm_H_H]; exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
      all_goals
        rw [gcomm_H_X]; split_ifs
        · exact Or.inr ⟨-1, 1, Or.inr rfl, Or.inr rfl, by rw [neg_one_mul]⟩
        · exact Or.inl ⟨1, Or.inl rfl, by rw [one_smul]⟩
  · rcases LC_cases hC with rfl | rfl <;>
      exact Or.inl ⟨1, Or.inl rfl, by rw [H_herm, H_sq, one_smul]⟩

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

def Qz : Fin 3 → ZMod 2 × ZMod 2 := fun _ => ((0 : ZMod 2), (1 : ZMod 2))

lemma Qop_Qz (c : V3) : Qop Qz c = pauliXZ 0 c := by
  rw [Qop_def]
  simp only [Qz, mul_zero, zero_mul, ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul, mul_one]
  rfl

lemma zsign_eq_sg (a : ZMod 2) : zsign a = sg a := by
  rcases zmod2_cases a with rfl | rfl
  · rw [sg_zero, zsign_zero]
  · rw [sg_one, zsign_one]

lemma Z_X_swap (c x : V3) : pauliXZ 0 c * pauliXZ x 0 = sg (c ⬝ᵥ x) • (pauliXZ x 0 * pauliXZ 0 c) := by
  rw [pXZ_mul, pXZ_mul, zero_dotProduct, sg_zero, one_smul, zero_add, add_zero, add_zero, zero_add]

lemma Z_H (c : V3) (q : Fin 3) : pauliXZ 0 c * H q = sg (c q) • (H q * pauliXZ 0 c) := by
  rw [H_comm_P q 0 c rfl, smul_smul, sg_sq, one_smul]

lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

lemma X_H (q r : Fin 3) (h : r ≠ q) : Xq r * H q = H q * Xq r :=
  (H_comm_of q (e r) 0 (by rw [e_apply, if_neg h.symm]) rfl).symm

lemma G0_herm : G0ᴴ = G0 := by
  rw [G0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Xq_herm, H_herm, H_herm,
    ← Matrix.mul_assoc, X_H 1 2 (by decide), Matrix.mul_assoc, X_H 0 2 (by decide),
    ← Matrix.mul_assoc, H_comm_H 1 0 (by decide)]

lemma X_comm (q r : Fin 3) : Xq q * Xq r = Xq r * Xq q := by
  unfold Xq; rw [pXZ_comm_iff]; simp

lemma G1_herm : G1ᴴ = G1 := by
  rw [G1, Matrix.conjTranspose_mul, Xq_herm, Xq_herm, X_comm]

lemma gens_herm (j : Fin 3) : (gens j)ᴴ = gens j := by
  rcases fin3_cases j with rfl | rfl | rfl
  · exact G0_herm
  · exact G1_herm
  · show (1 : Op 3)ᴴ = 1; exact Matrix.conjTranspose_one

lemma X_sq (q : Fin 3) : Xq q * Xq q = 1 := by
  unfold Xq; rw [pXZ_sq, zero_dotProduct, sg_zero, one_smul]

lemma G0_sq : G0 * G0 = 1 := by
  have hX : Xq 2 * (H 0 * H 1) = H 0 * H 1 * Xq 2 := by
    rw [← Matrix.mul_assoc, X_H 0 2 (by decide), Matrix.mul_assoc, X_H 1 2 (by decide),
      ← Matrix.mul_assoc]
  have hH : H 1 * H 0 = H 0 * H 1 := H_comm_H 1 0 (by decide)
  calc G0 * G0 = H 0 * H 1 * (Xq 2 * (H 0 * H 1)) * Xq 2 := by rw [G0]; simp only [Matrix.mul_assoc]
    _ = H 0 * H 1 * (H 0 * H 1 * Xq 2) * Xq 2 := by rw [hX]
    _ = H 0 * (H 1 * H 0) * H 1 * (Xq 2 * Xq 2) := by simp only [Matrix.mul_assoc]
    _ = (H 0 * H 0) * (H 1 * H 1) := by rw [hH, X_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [H_sq, H_sq, Matrix.one_mul]

lemma G1_sq : G1 * G1 = 1 := by
  rw [G1, show Xq 0 * Xq 1 * (Xq 0 * Xq 1) = Xq 0 * (Xq 1 * Xq 0) * Xq 1 by
    simp only [Matrix.mul_assoc], X_comm 1 0, show Xq 0 * (Xq 0 * Xq 1) * Xq 1 =
    (Xq 0 * Xq 0) * (Xq 1 * Xq 1) by simp only [Matrix.mul_assoc], X_sq, X_sq, Matrix.one_mul]

lemma gens_unitary (j : Fin 3) : gens j * (gens j)ᴴ = 1 := by
  rw [gens_herm]
  rcases fin3_cases j with rfl | rfl | rfl
  · exact G0_sq
  · exact G1_sq
  · show (1 : Op 3) * 1 = 1; exact Matrix.one_mul 1

lemma lprod_unitary (m : Fin 3 → ZMod 2) : ∀ l : List (Fin 3),
    lprod gens m l * (lprod gens m l)ᴴ = 1 := by
  intro l
  induction l with
  | nil => simp [lprod_nil]
  | cons j l ih =>
    rw [lprod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lprod gens m l),
      ih, Matrix.one_mul]
    split_ifs
    · exact gens_unitary j
    · simp

def vv : Fin 3 → V3 := ![e 0 + e 1 + e 2, e 0 + e 1, 0]

lemma comm_mul {Z A B : Op 3} {α β : ℂ} (hA : Z * A = α • (A * Z)) (hB : Z * B = β • (B * Z)) :
    Z * (A * B) = (α * β) • (A * B * Z) := by
  rw [← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.mul_assoc, hB, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc]

lemma Z_X (c : V3) (r : Fin 3) : pauliXZ 0 c * Xq r = sg (c r) • (Xq r * pauliXZ 0 c) := by
  unfold Xq; rw [Z_X_swap, dot_e']

lemma hv : ∀ j, IsDressingSupport Qz (gens j) (vv j) := by
  intro j c
  rw [Qop_Qz]
  have hs : ∀ v : V3, (∑ r, c r * v r) = c ⬝ᵥ v := fun v => rfl
  rcases fin3_cases j with rfl | rfl | rfl
  · show pauliXZ 0 c * (H 0 * H 1 * Xq 2) =
      zsign (∑ r, c r * (e 0 + e 1 + e 2) r) • (H 0 * H 1 * Xq 2 * pauliXZ 0 c)
    rw [hs, zsign_eq_sg, dotProduct_add, dotProduct_add, dot_e', dot_e', dot_e', sg_add, sg_add]
    exact comm_mul (comm_mul (Z_H c 0) (Z_H c 1)) (Z_X c 2)
  · show pauliXZ 0 c * (Xq 0 * Xq 1) = zsign (∑ r, c r * (e 0 + e 1) r) • (Xq 0 * Xq 1 * pauliXZ 0 c)
    rw [hs, zsign_eq_sg, dotProduct_add, dot_e', dot_e', sg_add]
    exact comm_mul (Z_X c 0) (Z_X c 1)
  · show pauliXZ 0 c * 1 = zsign (∑ r, c r * (0 : V3) r) • (1 * pauliXZ 0 c)
    simp [zsign_zero]

lemma hex : PrimarySupportExact Qz F.gen := by
  refine ⟨vv, hv, fun m => ⟨fun h0 => ?_, fun ⟨u, c, hc⟩ => ?_⟩⟩
  · have hsum : (∑ j, m j • vv j) = m 0 • (e 0 + e 1 + e 2) + m 1 • (e 0 + e 1) := by
      rw [Fin.sum_univ_three]; simp [vv]
    rw [hsum] at h0
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := e_vals
    have hm0 : m 0 = 0 := by
      have := congrFun h0 2
      simpa [h02, h12, h22] using this
    have hm1 : m 1 = 0 := by
      have := congrFun h0 0
      simpa [h00, h10, h20, hm0] using this
    refine ⟨0, 0, ?_⟩
    rw [Qop_zero, pow_zero, one_smul]
    show orderedProd gens m = 1
    simp [orderedProd, List.finRange_succ, hm0, hm1, gens]
  · have h1 := HS_orderedProd hv m
    have h2 : IsDressingSupport Qz (orderedProd F.gen m) 0 := by
      rw [hc]; exact HS_QD (QD_smul ⟨1, c, by rw [one_smul]⟩ _)
    exact HS_unique (lprod_unitary m _) h1 h2

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

lemma pd_sub {D : Op 3} (hD : D ∈ pauliDressings F) : D ∈ dressings F := by
  obtain ⟨q, a, b, C, hC, rfl⟩ := hD
  exact Or.inl ⟨singlePauli q a b, Or.inl ⟨q, a, b, rfl⟩, C, hC.1, rfl⟩

lemma DR_form {D : Op 3} (hD : DR D) : ∃ (α : ℂ) (c : V3), α ≠ 0 ∧ D = α • pauliXZ 0 c ∧
    ((α = 1 ∨ α = -1) ∧ c = 0 ∨ (α = Complex.I ∨ α = -Complex.I) ∧ (c = e 0 ∨ c = e 1)) := by
  rcases hD with ⟨s, hs, rfl⟩ | ⟨s, q, hs, hq, rfl⟩
  · refine ⟨s, 0, ?_, by rw [pXZ00], Or.inl ⟨hs, rfl⟩⟩
    rcases hs with rfl | rfl <;> norm_num
  · refine ⟨s * Complex.I, e q, ?_, rfl, Or.inr ⟨?_, ?_⟩⟩
    · rcases hs with rfl | rfl <;> simp
    · rcases hs with rfl | rfl <;> simp
    · rcases hq with rfl | rfl <;> simp

lemma DR_weight {D : Op 3} (hD : DR D) : IsPauliWeightLE D 1 := by
  obtain ⟨α, c, -, rfl, h⟩ := DR_form hD
  rcases h with ⟨hα, rfl⟩ | ⟨hα, hc⟩
  · refine ⟨if α = 1 then 0 else 2, 0, 0, ?_, ?_⟩
    · rcases hα with rfl | rfl
      · simp
      · rw [if_neg (by norm_num), pow_two, Complex.I_mul_I]
    · unfold GoodQLTC.pauliWeight; simp
  · refine ⟨if α = Complex.I then 1 else 3, 0, c, ?_, ?_⟩
    · rcases hα with rfl | rfl
      · simp
      · have : Complex.I ≠ -Complex.I := by
          intro h; have := congrArg Complex.im h; norm_num at this
        rw [if_neg this.symm]; congr 1
        rw [pow_succ, pow_two, Complex.I_mul_I]; ring
    · unfold GoodQLTC.pauliWeight
      apply Finset.card_le_one.2
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq, not_true,
        false_or] at hi hj
      rcases hc with rfl | rfl <;> simp only [e_apply] at hi hj <;> split_ifs at hi hj <;> simp_all

lemma DR_comm {D D' : Op 3} (hD : DR D) (hD' : DR D') : Commute D D' := by
  obtain ⟨α, c, -, rfl, -⟩ := DR_form hD
  obtain ⟨β, d, -, rfl, -⟩ := DR_form hD'
  show α • pauliXZ 0 c * β • pauliXZ 0 d = β • pauliXZ 0 d * α • pauliXZ 0 c
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm α β]
  congr 1
  rw [pXZ_comm_iff]; simp

lemma hQ : IsDressingAxis F Qz := by
  refine ⟨fun q => by simp [Qz], ?_⟩
  intro D hD c x z hc hDe q
  obtain ⟨α, d, hα, rfl, -⟩ := DR_form (dress_DR (pd_sub hD))
  obtain ⟨hx, hz⟩ := pXZ_repr hα hDe
  subst hx; subst hz
  rcases zmod2_cases (d q) with h | h
  · left; simp [h]
  · right; simp [h, Qz]

/-! ### Effectively measured operators are Hermitian -/

/-- Scalar multiples `α Z^c` (no `Z` on qubit 2) whose phase is real iff `c` has even weight. -/
def KK (A : Op 3) : Prop :=
  ∃ (α : ℂ) (c : V3), c 2 = 0 ∧ star α = α * sg (c 0 + c 1) ∧ A = α • pauliXZ 0 c

lemma KK_one : KK 1 := ⟨1, 0, rfl, by simp [sg_zero], by rw [pXZ00, one_smul]⟩

lemma KK_of_DR {D : Op 3} (hD : DR D) : KK D := by
  rcases hD with ⟨s, hs, rfl⟩ | ⟨s, q, hs, hq, rfl⟩
  · refine ⟨s, 0, rfl, ?_, by rw [pXZ00]⟩
    rcases hs with rfl | rfl <;> simp [sg_zero]
  · refine ⟨s * Complex.I, e q, ?_, ?_, rfl⟩
    · rcases hq with rfl | rfl <;> simp [e_apply]
    · have hp : e q 0 + e q 1 = 1 := by rcases hq with rfl | rfl <;> simp [e_apply]
      rw [hp, sg_one]
      rcases hs with rfl | rfl <;> simp [Complex.conj_I]

lemma KK_mul {A B : Op 3} (hA : KK A) (hB : KK B) : KK (A * B) := by
  obtain ⟨α, c, hc, hα, rfl⟩ := hA
  obtain ⟨β, d, hd, hβ, rfl⟩ := hB
  refine ⟨α * β, c + d, by simp [hc, hd], ?_, ?_⟩
  · rw [star_mul', hα, hβ]; simp only [Pi.add_apply, sg_add]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, pXZ_mul, smul_smul, smul_smul, dotProduct_zero, sg_zero,
      add_zero, mul_one]

def Moves (U : Op 3) : Prop := ∀ A, KK A → ∃ A', KK A' ∧ U * A = A' * U

lemma moves_of_comm {U : Op 3} (h : ∀ c : V3, ∃ t : ZMod 2, U * pauliXZ 0 c = sg t • (pauliXZ 0 c * U)) :
    Moves U := by
  rintro A ⟨α, c, hc, hα, rfl⟩
  obtain ⟨t, ht⟩ := h c
  refine ⟨(α * sg t) • pauliXZ 0 c, ⟨α * sg t, c, hc, ?_, rfl⟩, ?_⟩
  · rw [star_mul', hα, star_sg]; ring
  · rw [Matrix.mul_smul, ht, smul_smul, Matrix.smul_mul]

lemma X_Z (r : Fin 3) (c : V3) : Xq r * pauliXZ 0 c = sg (c r) • (pauliXZ 0 c * Xq r) := by
  unfold Xq
  rw [pXZ_mul, pXZ_mul, zero_dotProduct, sg_zero, one_smul, dot_e', zero_add, add_zero,
    add_zero, zero_add, smul_smul, sg_sq, one_smul]

lemma moves_of_factor {U : Op 3} (hU : U ∈ factorSet F) : Moves U := by
  apply moves_of_comm
  intro c
  rcases factor_cases hU with rfl | rfl | rfl | rfl | rfl
  · exact ⟨c 0, H_comm_P 0 0 c rfl⟩
  · exact ⟨c 1, H_comm_P 1 0 c rfl⟩
  · exact ⟨c 2, X_Z 2 c⟩
  · exact ⟨c 0, X_Z 0 c⟩
  · exact ⟨c 1, X_Z 1 c⟩

lemma ofFn_KK : ∀ (L : List (Op 3)), (∀ U ∈ L, Moves U) → ∀ d : Fin L.length → Op 3,
    (∀ i, KK (d i)) → ∃ K, KK K ∧ (List.ofFn (fun i => d i * L.get i)).prod = K * L.prod := by
  intro L
  induction L with
  | nil => intro _ d _; exact ⟨1, KK_one, by simp⟩
  | cons U L ih =>
    intro hL d hd
    obtain ⟨K, hK, heq⟩ := ih (fun V hV => hL V (List.mem_cons_of_mem _ hV)) (fun i => d i.succ)
      (fun i => hd i.succ)
    obtain ⟨K', hK', hU⟩ := hL U List.mem_cons_self K hK
    refine ⟨d 0 * K', KK_mul (hd 0) hK', ?_⟩
    rw [List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hf : (fun i : Fin L.length => d i.succ * (U :: L).get i.succ) =
        (fun i => d i.succ * L.get i) := rfl
    have h0 : (U :: L).get 0 = U := rfl
    rw [hf, heq, h0, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU]
    simp only [Matrix.mul_assoc]

lemma comm_mul' {Z A B : Op 3} {α β : ℂ} (hA : A * Z = α • (Z * A)) (hB : B * Z = β • (Z * B)) :
    A * B * Z = (α * β) • (Z * (A * B)) := by
  rw [Matrix.mul_assoc, hB, Matrix.mul_smul, ← Matrix.mul_assoc, hA, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, mul_comm α β]

lemma KG_herm {K G : Op 3} (hK : KK K) (hG : Gᴴ = G)
    (hc : ∀ c : V3, c 2 = 0 → G * pauliXZ 0 c = sg (c 0 + c 1) • (pauliXZ 0 c * G)) :
    (K * G)ᴴ = K * G := by
  obtain ⟨α, c, hc2, hα, rfl⟩ := hK
  rw [Matrix.conjTranspose_mul, hG, Matrix.conjTranspose_smul, pXZ_ct, dotProduct_zero, sg_zero,
    one_smul, Matrix.mul_smul, hc c hc2, smul_smul, hα, Matrix.smul_mul, mul_assoc, sg_sq, mul_one]

lemma effM_herm : ∀ M ∈ effMeasured F, Mᴴ = M := by
  rintro M ⟨j, d, hd, rfl⟩
  rcases fin3_cases j with rfl | rfl | rfl
  · obtain ⟨K, hK, heq⟩ := ofFn_KK (F.factors 0) (fun U hU => moves_of_factor ⟨0, hU⟩) d
      (fun i => (hd i).elim (fun h => h ▸ KK_one) (fun h => KK_of_DR (dress_DR h)))
    rw [heq, ← F.gen_eq 0]
    refine KG_herm hK G0_herm (fun c hc2 => ?_)
    show H 0 * H 1 * Xq 2 * pauliXZ 0 c = _
    rw [comm_mul' (comm_mul' (H_comm_P 0 0 c rfl) (H_comm_P 1 0 c rfl)) (X_Z 2 c), hc2, sg_zero,
      mul_one, sg_add]; rfl
  · obtain ⟨K, hK, heq⟩ := ofFn_KK (F.factors 1) (fun U hU => moves_of_factor ⟨1, hU⟩) d
      (fun i => (hd i).elim (fun h => h ▸ KK_one) (fun h => KK_of_DR (dress_DR h)))
    rw [heq, ← F.gen_eq 1]
    refine KG_herm hK G1_herm (fun c _ => ?_)
    show Xq 0 * Xq 1 * pauliXZ 0 c = _
    rw [comm_mul' (X_Z 0 c) (X_Z 1 c), sg_add]; rfl
  · have h0 : ∀ f : Fin (F.factors 2).length → Op 3, (List.ofFn f).prod = 1 := by
      intro f
      have : (F.factors 2).length = 0 := rfl
      rw [List.ofFn_eq_nil_iff.mpr this, List.prod_nil]
    rw [h0, Matrix.conjTranspose_one]

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

def ψ0 : Vec 3 := fun b => if b 0 + b 1 = 1 then 1 / 2 else 0

lemma sqNorm_ψ0 : IsUnitVec ψ0 := by
  unfold IsUnitVec sqNorm ψ0
  have h : ∀ b : V3, ‖(if b 0 + b 1 = 1 then (1 / 2 : ℂ) else 0)‖ ^ 2 =
      if b 0 + b 1 = 1 then 1 / 4 else 0 := by
    intro b; split_ifs <;> norm_num
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun b : V3 => b 0 + b 1 = 1).card = 4 := by decide
  rw [hc]; norm_num

lemma X_mulVec (q : Fin 3) (v : Vec 3) (b : V3) : (Xq q *ᵥ v) b = v (b + e q) := by
  rw [Xq, pXZ_mulVec, zero_dotProduct, sg_zero, one_mul]

lemma G1_mulVec (v : Vec 3) (b : V3) : (G1 *ᵥ v) b = v (b + e 0 + e 1) := by
  rw [G1, ← Matrix.mulVec_mulVec, X_mulVec, X_mulVec]

lemma G0_mulVec (v : Vec 3) (b : V3) :
    (G0 *ᵥ v) b = (c2 * c2) * ((1 - Complex.I * sg (b 0)) * (1 - Complex.I * sg (b 1))) *
      v (b + e 0 + e 1 + e 2) := by
  rw [G0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, H_mulVec, H_mulVec, X_mulVec]
  obtain ⟨h00, h01, -⟩ := e_vals
  rw [Pi.add_apply, h01, add_zero]
  ring

lemma sum01 (b : V3) : (b + e 0 + e 1) 0 + (b + e 0 + e 1) 1 = b 0 + b 1 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, -⟩ := e_vals
  simp only [Pi.add_apply, h00, h01, h10, h11]
  linear_combination two_z

lemma sum012 (b : V3) : (b + e 0 + e 1 + e 2) 0 + (b + e 0 + e 1 + e 2) 1 = b 0 + b 1 := by
  obtain ⟨-, -, -, -, -, -, h20, h21, -⟩ := e_vals
  rw [Pi.add_apply, Pi.add_apply (b + e 0 + e 1) (e 2) 1, h20, h21, add_zero, add_zero, sum01]

lemma pair_one (b : V3) (h : b 0 + b 1 = 1) :
    (1 - Complex.I * sg (b 0)) * (1 - Complex.I * sg (b 1)) = 2 := by
  have h1 : b 1 = b 0 + 1 := by linear_combination h - (b 0) * two_z
  rw [h1, sg_add, sg_one]
  have hs := sg_sq (b 0)
  linear_combination (-(Complex.I * Complex.I)) * hs - Complex.I_mul_I

lemma pair_zero (b : V3) (h : b 0 + b 1 = 0) :
    (1 - Complex.I * sg (b 0)) * (1 - Complex.I * sg (b 1)) = -2 * Complex.I * sg (b 0) := by
  have h1 : b 1 = b 0 := by linear_combination h - (b 0) * two_z
  rw [h1]
  have hs := sg_sq (b 0)
  linear_combination (Complex.I * Complex.I) * hs + Complex.I_mul_I

lemma gens_fix (j : Fin 3) : F.gen j *ᵥ ψ0 = ψ0 := by
  rcases fin3_cases j with rfl | rfl | rfl
  · funext b
    show (G0 *ᵥ ψ0) b = ψ0 b
    rw [G0_mulVec]
    unfold ψ0
    rw [sum012]
    split_ifs with h
    · rw [pair_one b h, c2_sq]; ring
    · ring
  · funext b
    show (G1 *ᵥ ψ0) b = ψ0 b
    rw [G1_mulVec]; unfold ψ0; rw [sum01]
  · show (1 : Op 3) *ᵥ ψ0 = ψ0; exact Matrix.one_mulVec _

lemma mem_stab (φ : Vec 3) : φ ∈ stabSpace F.gen ↔ ∀ j, F.gen j *ᵥ φ = φ := by
  unfold stabSpace
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

lemma ψ0_ne : ψ0 ≠ 0 := by
  intro h
  have := congrFun h (e 0)
  obtain ⟨h00, h01, -⟩ := e_vals
  simp [ψ0, h00, h01] at this

lemma stab_eq : stabSpace F.gen = Submodule.span ℂ {ψ0} := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_stab] at hφ
    have h0 : ∀ b, (c2 * c2) * ((1 - Complex.I * sg (b 0)) * (1 - Complex.I * sg (b 1))) *
        φ (b + e 0 + e 1 + e 2) = φ b := fun b => by
      have := congrFun (hφ 0) b
      rwa [show F.gen 0 = G0 from rfl, G0_mulVec] at this
    have h1 : ∀ b, φ (b + e 0 + e 1) = φ b := fun b => by
      have := congrFun (hφ 1) b
      rwa [show F.gen 1 = G1 from rfl, G1_mulVec] at this
    have hshift : ∀ b, φ (b + e 0 + e 1 + e 2) = φ (b + e 2) := by
      intro b
      rw [show b + e 0 + e 1 + e 2 = (b + e 2) + e 0 + e 1 by abel, h1]
    -- vanishing on `b 0 + b 1 = 0`
    have hz : ∀ b : V3, b 0 + b 1 = 0 → φ b = 0 := by
      intro b hb
      have hb2 : (b + e 2) 0 + (b + e 2) 1 = 0 := by
        obtain ⟨-, -, -, -, -, -, h20, h21, -⟩ := e_vals
        simp only [Pi.add_apply, h20, h21, add_zero]; exact hb
      have e1 := h0 b
      have e2 := h0 (b + e 2)
      rw [pair_zero b hb, c2_sq, hshift] at e1
      rw [pair_zero _ hb2, c2_sq, hshift, add_assoc, add_self_v, add_zero] at e2
      obtain ⟨-, -, -, -, -, -, h20, -⟩ := e_vals
      rw [Pi.add_apply, h20, add_zero] at e2
      have hI := Complex.I_mul_I
      have hs := sg_sq (b 0)
      have : φ b = -φ b := by
        calc φ b = 1 / 2 * (-2 * Complex.I * sg (b 0)) * φ (b + e 2) := e1.symm
          _ = 1 / 2 * (-2 * Complex.I * sg (b 0)) * (1 / 2 * (-2 * Complex.I * sg (b 0)) * φ b) := by
              rw [e2]
          _ = (Complex.I * Complex.I) * (sg (b 0) * sg (b 0)) * φ b := by ring
          _ = -φ b := by rw [hI, hs]; ring
      have h2 : (2 : ℂ) * φ b = 0 := by linear_combination this
      simpa using h2
    -- constancy on `b 0 + b 1 = 1`
    have hc : ∀ b : V3, b 0 + b 1 = 1 → φ (b + e 2) = φ b := by
      intro b hb
      have e1 := h0 b
      rw [pair_one b hb, c2_sq, hshift] at e1
      rw [← e1]; ring
    have hconst : ∀ b : V3, b 0 + b 1 = 1 → φ b = φ (e 0) := by
      intro b hb
      have hb' : b = b 0 • e 0 + b 1 • e 1 + b 2 • e 2 := by
        funext q; fin_cases q <;> simp [e_apply]
      have he0 : (e 0) 0 + (e 0) 1 = 1 := by obtain ⟨h00, h01, -⟩ := e_vals; rw [h00, h01, add_zero]
      have he1 : (e 1) 0 + (e 1) 1 = 1 := by
        obtain ⟨-, -, -, h10, h11, -⟩ := e_vals; rw [h10, h11, zero_add]
      have hφe1 : φ (e 1) = φ (e 0) := by
        rw [← h1 (e 0), add_self_v, zero_add]
      have hcases : (b 0 = 1 ∧ b 1 = 0) ∨ (b 0 = 0 ∧ b 1 = 1) := by
        rcases zmod2_cases (b 0) with h | h <;> rcases zmod2_cases (b 1) with h' | h'
        · exfalso; rw [h, h'] at hb; exact absurd hb (by decide)
        · right; exact ⟨h, h'⟩
        · left; exact ⟨h, h'⟩
        · exfalso; rw [h, h'] at hb; exact absurd hb (by decide)
      rw [hb']
      rcases hcases with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases zmod2_cases (b 2) with h'' | h'' <;>
        rw [h, h', h''] <;> simp only [zero_smul, one_smul, add_zero, zero_add]
      · exact hc _ he0
      · exact hφe1
      · rw [hc _ he1]; exact hφe1

    rw [Submodule.mem_span_singleton]
    refine ⟨2 * φ (e 0), ?_⟩
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, ψ0]
    rcases zmod2_cases (b 0 + b 1) with hb | hb
    · rw [if_neg (by rw [hb]; decide), hz b hb, mul_zero]
    · rw [if_pos hb, hconst b hb]; ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (mem_stab ψ0).2 gens_fix

lemma huniq : Module.finrank ℂ (stabSpace F.gen) = 1 := by
  rw [stab_eq, finrank_span_singleton ψ0_ne]

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

lemma hA : Admissible F Qz :=
  ⟨gens_herm, huniq, fun D hD => DR_weight (dress_DR (pd_sub hD)),
    fun D hD D' hD' => DR_comm (dress_DR (pd_sub hD)) (dress_DR (pd_sub hD')), hQ, hex, effM_herm⟩

def xs : Fin 3 → V3 := ![e 0 + e 1 + e 2, e 0 + e 1, 0]
def zs : Fin 3 → V3 := ![0, 0, e 0 + e 1]
def PP : Fin 3 → Op 3 := fun j => pauliXZ (xs j) (zs j)

lemma zx_zero (j : Fin 3) : zs j ⬝ᵥ xs j = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> simp [xs, zs]

lemma PP_herm (j : Fin 3) : (PP j)ᴴ = PP j := by
  rw [PP, pXZ_ct, zx_zero, sg_zero, one_smul]

lemma gcomm_unitary_comm {A Z : Op 3} {σ : ℂ} (hA : A * Aᴴ = 1) (hZ : Z * Zᴴ = 1)
    (h : A * Z = σ • (Z * A)) : gcomm A Z = σ • 1 := by
  unfold gcomm
  rw [h, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A Aᴴ, hA, Matrix.one_mul, hZ]

lemma Zc_unitary (c : V3) : pauliXZ 0 c * (pauliXZ 0 c)ᴴ = 1 := pXZ_mul_ct 0 c

lemma gcomm_smul_right (A Z : Op 3) (α : ℂ) (hα : α * star α = 1) :
    gcomm A (α • Z) = gcomm A Z := by
  have h1 : star α * α = 1 := by rw [mul_comm]; exact hα
  unfold gcomm
  rw [Matrix.conjTranspose_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, h1, hα, one_smul]

lemma P_Z (x z c : V3) : pauliXZ x z * pauliXZ 0 c = sg (c ⬝ᵥ x) • (pauliXZ 0 c * pauliXZ x z) := by
  rw [pXZ_mul, pXZ_mul, dotProduct_zero, sg_zero, one_smul, add_zero, zero_add, add_comm z c,
    smul_smul, sg_sq, one_smul]

lemma G0_Z (c : V3) : G0 * pauliXZ 0 c = (sg (c 0) * sg (c 1) * sg (c 2)) • (pauliXZ 0 c * G0) :=
  comm_mul' (comm_mul' (H_comm_P 0 0 c rfl) (H_comm_P 1 0 c rfl)) (X_Z 2 c)

lemma G1_Z (c : V3) : G1 * pauliXZ 0 c = (sg (c 0) * sg (c 1)) • (pauliXZ 0 c * G1) :=
  comm_mul' (X_Z 0 c) (X_Z 1 c)

lemma G0_unit : G0 * G0ᴴ = 1 := by rw [G0_herm]; exact G0_sq
lemma G1_unit : G1 * G1ᴴ = 1 := by rw [G1_herm]; exact G1_sq

lemma hPP : IsValidProxySet F PP := by
  refine ⟨fun j => ⟨⟨0, xs j, zs j, by simp [PP]⟩, PP_herm j⟩, ?_, ?_, ?_⟩
  · intro j D hD
    rcases dress_DR hD with ⟨s, hs, rfl⟩ | ⟨s, q, hs, hq, rfl⟩
    · have hs1 : s * star s = 1 := by rcases hs with rfl | rfl <;> simp
      have h1 : ∀ A : Op 3, A * Aᴴ = 1 → gcomm A (s • 1) = 1 := by
        intro A hA'
        rw [gcomm_smul_right A 1 s hs1]
        unfold gcomm; rw [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, hA']
      rw [h1 (F.gen j) (gens_unitary j), h1 (PP j) (pXZ_mul_ct _ _)]
      exact ⟨Or.inl rfl, rfl⟩
    · have hα : s * Complex.I * star (s * Complex.I) = 1 := by
        rcases hs with rfl | rfl <;> simp [Complex.conj_I]
      rw [gcomm_smul_right _ _ _ hα, gcomm_smul_right _ _ _ hα]
      have hq01 : (e q) 0 + (e q) 1 = 1 ∧ (e q) 2 = 0 := by
        rcases hq with rfl | rfl <;> simp [e_apply]
      have hsg : sg ((e q) 0) * sg ((e q) 1) = -1 := by rw [← sg_add, hq01.1, sg_one]
      rcases fin3_cases j with rfl | rfl | rfl
      · have hg : gcomm G0 (pauliXZ 0 (e q)) = -1 := by
          rw [gcomm_unitary_comm G0_unit (Zc_unitary _) (G0_Z (e q)), hq01.2, sg_zero,
            mul_one, hsg, neg_one_smul]
        have hp : gcomm (pauliXZ (xs 0) (zs 0)) (pauliXZ 0 (e q)) = -1 := by
          rw [gcomm_unitary_comm (pXZ_mul_ct _ _) (Zc_unitary _) (P_Z _ _ (e q))]
          simp only [xs, Matrix.cons_val_zero, dotProduct_add, dot_e']
          rw [hq01.2, add_zero, hq01.1, sg_one, neg_one_smul]
        exact ⟨Or.inr hg, hp.trans hg.symm⟩
      · have hg : gcomm G1 (pauliXZ 0 (e q)) = -1 := by
          rw [gcomm_unitary_comm G1_unit (Zc_unitary _) (G1_Z (e q)), hsg,
            neg_one_smul]
        have hp : gcomm (pauliXZ (xs 1) (zs 1)) (pauliXZ 0 (e q)) = -1 := by
          rw [gcomm_unitary_comm (pXZ_mul_ct _ _) (Zc_unitary _) (P_Z _ _ (e q))]
          simp only [xs, Matrix.cons_val_one, Matrix.cons_val_zero, dotProduct_add, dot_e']
          rw [hq01.1, sg_one, neg_one_smul]
        exact ⟨Or.inr hg, hp.trans hg.symm⟩
      · have hg : gcomm (1 : Op 3) (pauliXZ 0 (e q)) = 1 := by
          unfold gcomm; rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Zc_unitary]
        have hp : gcomm (pauliXZ (xs 2) (zs 2)) (pauliXZ 0 (e q)) = 1 := by
          rw [gcomm_unitary_comm (pXZ_mul_ct _ _) (Zc_unitary _) (P_Z _ _ (e q))]
          simp [xs, sg_zero]
        exact ⟨Or.inl hg, hp.trans hg.symm⟩
  · intro i j
    have hu : ∀ k, PP k * (PP k)ᴴ = 1 := fun k => pXZ_mul_ct _ _
    have hc : PP i * PP j = PP j * PP i := by
      unfold PP; rw [pXZ_comm_iff]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [xs, zs, dotProduct_add, add_dotProduct, dot_e, dot_e', e_vals] <;> decide
    rw [gcomm_unitary_comm (hu i) (hu j) (by rw [hc, one_smul]), one_smul]
  · rintro m ⟨c, hc⟩
    have fac : ∀ j, (if m j = 1 then PP j else 1) = pauliXZ (m j • xs j) (m j • zs j) := by
      intro j
      rcases zmod2_cases (m j) with h | h <;> rw [h]
      · rw [if_neg (by decide), zero_smul, zero_smul, pXZ00]
      · rw [if_pos rfl, one_smul, one_smul]; rfl
    have hop : orderedProd PP m = (if m 0 = 1 then PP 0 else 1) *
        ((if m 1 = 1 then PP 1 else 1) * ((if m 2 = 1 then PP 2 else 1) * 1)) := by
      simp [orderedProd, List.finRange_succ]
    rw [hop, fac, fac, fac, Matrix.mul_one, pXZ_mul, Matrix.mul_smul, pXZ_mul, smul_smul, ← pXZ00]
      at hc
    have sg_ne : ∀ a : ZMod 2, sg a ≠ 0 := fun a => by
      rcases sg_cases a with h | h <;> rw [h] <;> norm_num
    obtain ⟨hx, hz⟩ := pXZ_repr (mul_ne_zero (sg_ne _) (sg_ne _)) hc
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := e_vals
    have hm0 : m 0 = 0 := by
      have := congrFun hx 2
      simpa [xs, h02, h12, h22] using this
    have hm1 : m 1 = 0 := by
      have := congrFun hx 0
      simpa [xs, h00, h10, h20, hm0] using this
    have hm2 : m 2 = 0 := by
      have := congrFun hz 0
      simpa [zs, h00, h10] using this
    funext k; rcases fin3_cases k with rfl | rfl | rfl <;> simp [hm0, hm1, hm2]

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

def φ0 : Vec 3 := fun b => if b 0 = b 1 then 1 / 2 else 0

lemma sqNorm_φ0 : IsUnitVec φ0 := by
  unfold IsUnitVec sqNorm φ0
  have h : ∀ b : V3, ‖(if b 0 = b 1 then (1 / 2 : ℂ) else 0)‖ ^ 2 =
      if b 0 = b 1 then 1 / 4 else 0 := by
    intro b; split_ifs <;> norm_num
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun b : V3 => b 0 = b 1).card = 4 := by decide
  rw [hc]; norm_num

def ZZ : Op 3 := pauliXZ 0 (e 0 + e 1)

lemma ZZ_mulVec (v : Vec 3) (b : V3) : (ZZ *ᵥ v) b = sg (b 0 + b 1) * v b := by
  rw [ZZ, pXZ_mulVec, add_zero, add_dotProduct, dot_e, dot_e]

lemma ZZ_ψ0 : ZZ *ᵥ ψ0 = -ψ0 := by
  funext b
  rw [ZZ_mulVec, Pi.neg_apply]
  unfold ψ0
  split_ifs with h
  · rw [h, sg_one]; ring
  · ring

lemma ZZ_φ0 : ZZ *ᵥ φ0 = φ0 := by
  funext b
  rw [ZZ_mulVec]
  unfold φ0
  split_ifs with h
  · have hz : b 1 + b 1 = 0 := by rcases zmod2_cases (b 1) with h' | h' <;> rw [h'] <;> decide
    rw [h, hz, sg_zero, one_mul]
  · ring

lemma PP_fix (j : Fin 3) : PP j *ᵥ φ0 = φ0 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := e_vals
  rcases fin3_cases j with rfl | rfl | rfl
  · funext b
    show (pauliXZ (e 0 + e 1 + e 2) 0 *ᵥ φ0) b = φ0 b
    rw [pXZ_mulVec, zero_dotProduct, sg_zero, one_mul]
    unfold φ0
    simp only [Pi.add_apply, h00, h01, h10, h11, h20, h21, add_zero, zero_add, add_left_inj]
  · funext b
    show (pauliXZ (e 0 + e 1) 0 *ᵥ φ0) b = φ0 b
    rw [pXZ_mulVec, zero_dotProduct, sg_zero, one_mul]
    unfold φ0
    simp only [Pi.add_apply, h00, h01, h10, h11, add_zero, zero_add, add_left_inj]
  · exact ZZ_φ0

/-- The dressings inserted on the factors `H_0, H_1, X_2` of `G_0`. -/
def dd : Fin (F.factors 0).length → Op 3 := fun i =>
  if i.val = 0 then Complex.I • Zq 0 else if i.val = 1 then Complex.I • Zq 1 else 1

def Mst : Op 3 := (List.ofFn (fun i => dd i * (F.factors 0).get i)).prod

lemma IZ_dress (q : Fin 3) (hq : q = 0 ∨ q = 1) : Complex.I • Zq q ∈ dressings F := by
  refine Or.inl ⟨Xq q, Or.inl ⟨q, 1, 0, ?_⟩, H q, (H_LC q hq).1, ?_⟩
  · unfold Xq singlePauli; rw [Pi.single_zero]; rfl
  · unfold Xq
    rw [gcomm_P_H, Pi.zero_apply, sg_zero, one_smul, if_neg]
    rw [e_apply, if_pos rfl]; exact one_ne_zero

lemma Mst_mem : Mst ∈ effMeasuredOf F 0 := by
  refine ⟨dd, fun i => ?_, rfl⟩
  unfold dd
  split_ifs
  · exact Or.inr (IZ_dress 0 (Or.inl rfl))
  · exact Or.inr (IZ_dress 1 (Or.inr rfl))
  · exact Or.inl rfl

lemma Mst_eq : Mst = -(ZZ * G0) := by
  unfold Mst dd
  show (List.ofFn (fun i : Fin 3 => (if i.val = 0 then Complex.I • Zq 0 else
    if i.val = 1 then Complex.I • Zq 1 else 1) * [H 0, H 1, Xq 2].get i)).prod = -(ZZ * G0)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp only [Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, if_true, Fin.val_one]
  have h01 : H 0 * Zq 1 = Zq 1 * H 0 := H_comm_of 0 0 (e 1) rfl (by rw [e_apply]; decide)
  have hzz : Zq 0 * Zq 1 = ZZ := by
    unfold Zq ZZ; rw [pXZ_mul, dotProduct_zero, sg_zero, one_smul, add_zero]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (H 0) (Zq 1), h01, Matrix.mul_assoc, ← Matrix.mul_assoc (Zq 0) (Zq 1), hzz,
    G0]
  simp only [Matrix.mul_assoc]

end

end CY

namespace CY
open B1P X41 CX

noncomputable section

lemma noisy_val : noisyAmp [PStep.meas 0 Mst] [false] ψ0 = ψ0 := by
  show proj false Mst *ᵥ ψ0 = ψ0
  have hM : Mst *ᵥ ψ0 = ψ0 := by
    rw [Mst_eq, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    rw [show G0 *ᵥ ψ0 = ψ0 from gens_fix 0, ZZ_ψ0, neg_neg]
  rw [proj_mulVec, hM]
  simp only [sgn, Bool.false_eq_true, if_false, one_smul]
  rw [← two_smul ℂ ψ0, smul_smul]; norm_num

lemma proxy_val : proxyAmp F PP [PStep.meas 0 Mst] 1 [false] φ0 = 0 := by
  show proj false (proxyOp F PP 1 Mst 0) *ᵥ φ0 = 0
  have hop : proxyOp F PP 1 Mst 0 = -(ZZ * PP 0) := by
    unfold proxyOp
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, show F.gen 0 = G0 from rfl,
      G0_herm, Mst_eq, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc ZZ, G0_sq, Matrix.mul_one]
  have hM : proxyOp F PP 1 Mst 0 *ᵥ φ0 = -φ0 := by
    rw [hop, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, PP_fix 0, ZZ_φ0]
  rw [proj_mulVec, hM]
  simp only [sgn, Bool.false_eq_true, if_false, one_smul, add_neg_cancel, smul_zero]

lemma sqNorm_zero' : sqNorm (0 : Vec 3) = 0 := by simp [sqNorm]

lemma steps_valid : ∀ s ∈ [PStep.meas (0 : Fin 3) Mst], s.Valid F := by
  intro s hs
  rw [List.mem_singleton] at hs
  subst hs
  exact Mst_mem

end

end CY

open CY in
theorem solution : ¬ (∀ {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hA : Admissible F Q) (hψ₀ : IsUnitVec ψ₀) (hst : ∀ j, F.gen j *ᵥ ψ₀ = ψ₀),
    (∀ P : Fin n → Op n, IsValidProxySet F P → ∀ φ₀ : Vec n, IsUnitVec φ₀ →
        (∀ j, P j *ᵥ φ₀ = φ₀) →
        (∀ steps : List (PStep n), (∀ s ∈ steps, s.Valid F) → ∀ bs : List Bool,
            sqNorm (noisyAmp steps bs ψ₀) = sqNorm (proxyAmp F P steps 1 bs φ₀)) ∧
        (∀ E ∈ Submonoid.closure (dataErrors F), ∀ j : Fin n, ∀ M ∈ effMeasuredOf F j,
            IsPauli (proxyOp F P E M j) ∧ (proxyOp F P E M j)ᴴ = proxyOp F P E M j)) ∧
      (PrimaryChoice F → ∃ (P : Fin n → Op n) (φ₀ : Vec n),
        IsValidProxySet F P ∧ IsUnitVec φ₀ ∧ ∀ j, P j *ᵥ φ₀ = φ₀)) := by
  intro h
  have h1 := ((h CY.F Qz ψ0 CY.hA sqNorm_ψ0 gens_fix).1 PP hPP φ0 sqNorm_φ0 PP_fix).1
    [PStep.meas 0 Mst] steps_valid [false]
  rw [noisy_val, proxy_val, sqNorm_zero'] at h1
  have h2 : sqNorm ψ0 = 1 := sqNorm_ψ0
  rw [h2] at h1
  exact one_ne_zero h1
