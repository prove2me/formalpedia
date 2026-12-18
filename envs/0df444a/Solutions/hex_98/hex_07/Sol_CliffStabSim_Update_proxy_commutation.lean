-- Prove2me | solution 1 for CliffStabSim.Update.proxy_commutation
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:31:24.505692+00:00
-- url     : https://prove2.me/submissions/3a370822-1831-4379-85d4-6fcdf2f11e8e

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


/-! ### The class of dressings compatible with the proxies -/

section Proxy

variable (P : Fin n → Op n)

/-- Unitary, sign-normalizing, commuting with Pauli dressings and generator commutators, and with
the same commutation signs against `P_i` and `G_i`. -/
def DD (D : Op n) : Prop :=
  Good F D ∧ (∀ a b, Commute (gcomm (F.gen a) (F.gen b)) D) ∧ (∀ i, gcomm (P i) D = gcomm (F.gen i) D)

omit hS in
lemma good_fix_factor {D U : Op n} (hD : Good F D) (hU : U ∈ factorSet F) : Fix U D := by
  rcases factor_cases F hU with h | h
  · exact pauli_fix_of_signnorm h hD.1 hD.2.1
  · exact fix_of_gcomm hD.1 (factor_unitary F hU) (good_key F ⟨hU, h.2⟩ hD)

omit hS in
lemma good_fix_error {D E : Op n} (hD : Good F D) (hE : E ∈ dataErrors F) : Fix E D := by
  rcases hE with ⟨q, a, b, rfl⟩ | hE
  · exact pauli_fix_of_signnorm (isPauli_single q a b) hD.1 hD.2.1
  · exact good_fix_factor F h91 hD hE.1

omit hS in
lemma good_gen_sign {D : Op n} (hD : Good F D) (i : Fin n) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ gcomm (F.gen i) D = σ • 1 ∧ F.gen i * D * (F.gen i)ᴴ = σ • D := by
  obtain ⟨σ, hσ, a1, -⟩ := gen_fix F h91 (j := i) (fun U hU => good_fix_factor F h91 hD hU)
  refine ⟨σ, hσ, ?_, a1⟩
  have hDu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hD.1
  simp only [gcomm]
  rw [a1, Matrix.smul_mul, hD.1]

omit h91 hS in
lemma conj_of_gcomm {X D : Op n} (hD : D * Dᴴ = 1) {σ : ℂ} (h : gcomm X D = σ • 1) :
    X * D * Xᴴ = σ • D := by
  have hD' : Dᴴ * D = 1 := mul_eq_one_comm.mp hD
  calc X * D * Xᴴ = X * D * Xᴴ * Dᴴ * D := by rw [Matrix.mul_assoc _ Dᴴ, hD', Matrix.mul_one]
    _ = σ • D := by rw [show X * D * Xᴴ * Dᴴ = gcomm X D from rfl, h, Matrix.smul_mul, Matrix.one_mul]

omit h91 hS in
lemma gcomm_mul_two {X D D' : Op n} (hX : X * Xᴴ = 1) (hD : D * Dᴴ = 1) (hD' : D' * D'ᴴ = 1)
    {σ σ' : ℂ} (h1 : X * D * Xᴴ = σ • D) (h2 : X * D' * Xᴴ = σ' • D') :
    gcomm X (D * D') = (σ * σ') • (1 : Op n) := by
  have hX' : Xᴴ * X = 1 := mul_eq_one_comm.mp hX
  calc gcomm X (D * D') = (X * D * Xᴴ) * (X * D' * Xᴴ) * (D'ᴴ * Dᴴ) := by
        simp only [gcomm, Matrix.conjTranspose_mul, Matrix.mul_assoc, mcl' hX']
    _ = (σ * σ') • (1 : Op n) := by
        rw [h1, h2]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mcl hD', hD]
        rw [mul_comm]

omit hS in
lemma DD_mul (hPu : ∀ i, P i * (P i)ᴴ = 1) {D D' : Op n} (hD : DD F P D) (hD' : DD F P D') :
    DD F P (D * D') := by
  obtain ⟨⟨hu, hn, hw⟩, hB, hv⟩ := hD
  obtain ⟨⟨hu', hn', hw'⟩, hB', hv'⟩ := hD'
  refine ⟨⟨mul_unitary F h91 hu hu', fun G hG => ?_, fun w hw0 => (hw w hw0).mul_left (hw' w hw0)⟩,
    fun a b => (hB a b).mul_right (hB' a b), fun i => ?_⟩
  · obtain ⟨s', hs', e'⟩ := hn' G hG
    obtain ⟨s, hs, e⟩ := hn G hG
    refine ⟨s * s', sign_mul hs hs', ?_⟩
    rw [Matrix.conjTranspose_mul]
    calc D * D' * G * (D'ᴴ * Dᴴ) = D * (D' * G * D'ᴴ) * Dᴴ := by simp only [Matrix.mul_assoc]
      _ = (s * s') • G := by rw [e', Matrix.mul_smul, Matrix.smul_mul, e, smul_smul, mul_comm s' s]
  · obtain ⟨σ, hσ, g1, -⟩ := good_gen_sign F h91 ⟨hu, hn, hw⟩ i
    obtain ⟨σ', hσ', g1', -⟩ := good_gen_sign F h91 ⟨hu', hn', hw'⟩ i
    rw [gcomm_mul_two (hPu i) hu hu' (conj_of_gcomm hu (by rw [hv i, g1]))
        (conj_of_gcomm hu' (by rw [hv' i, g1'])),
      gcomm_mul_two (gen_props F h91 i).1 hu hu' (conj_of_gcomm hu g1) (conj_of_gcomm hu' g1')]

omit hS in
lemma DD_smul {D : Op n} (hD : DD F P D) {c : ℂ} (hc : c * star c = 1) : DD F P (c • D) := by
  obtain ⟨⟨hu, hn, hw⟩, hB, hv⟩ := hD
  refine ⟨⟨?_, fun G hG => ?_, fun w hw0 => (hw w hw0).smul_left c⟩, fun a b => (hB a b).smul_right c,
    fun i => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, hc, one_smul]
  · obtain ⟨s, hs, e⟩ := hn G hG
    refine ⟨s, hs, ?_⟩
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e,
      smul_smul, hc, one_mul]
  · have := hv i
    simp only [gcomm] at this
    simp only [gcomm, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm (star c) c, hc, one_smul, one_smul]
    exact this

omit hS in
lemma DD_one (hPu : ∀ i, P i * (P i)ᴴ = 1) : DD F P 1 := by
  refine ⟨⟨by simp, fun G _ => ⟨1, Or.inl rfl, by simp⟩, fun w _ => Commute.one_left w⟩,
    fun a b => Commute.one_right _, fun i => ?_⟩
  simp only [gcomm, Matrix.mul_one, Matrix.conjTranspose_one, hPu i, (gen_props F h91 i).1]

omit hS in
lemma DD_ct (hPu : ∀ i, P i * (P i)ᴴ = 1) {D : Op n} (hD : DD F P D) : DD F P Dᴴ := by
  obtain ⟨⟨hu, hn, hw⟩, hB, hv⟩ := hD
  have hu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hu
  have hct : Dᴴ * Dᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hu'
  refine ⟨⟨hct, fun G hG => ?_, fun w hw0 => comm_ct F h91 (hw w hw0) hu⟩,
    fun a b => (comm_ct F h91 (hB a b).symm hu).symm, fun i => ?_⟩
  · obtain ⟨s, hs, e⟩ := hn G hG
    obtain ⟨σ, hσ, -, f2⟩ := fix_of_one_side hu hs e
    exact ⟨σ, hσ, by rw [Matrix.conjTranspose_conjTranspose]; exact f2⟩
  · obtain ⟨σ, hσ, g1, -⟩ := good_gen_sign F h91 ⟨hu, hn, hw⟩ i
    have hstar : star σ = σ := by rcases hσ with rfl | rfl <;> simp
    have key : ∀ X : Op n, X * Xᴴ = 1 → gcomm X D = σ • 1 → gcomm X Dᴴ = σ • 1 := by
      intro X hX h
      have h1 := conj_of_gcomm hu h
      have h2 : X * Dᴴ * Xᴴ = σ • Dᴴ := by
        have := congrArg Matrix.conjTranspose h1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_smul, hstar] at this
        rw [← this]; simp only [Matrix.mul_assoc]
      simp only [gcomm]
      rw [h2, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, hu']
    rw [key (P i) (hPu i) (by rw [hv i, g1]), key (F.gen i) (gen_props F h91 i).1 g1]

omit hS in
lemma DD_dressing (hP : IsValidProxySet F P) {D : Op n} (hD : D ∈ dressings F) : DD F P D :=
  ⟨good_dressing F h91 hD, fun a b => B_comm_dressing F h91 hD a b, fun i => (hP.2.1 i D hD).2⟩

omit hS in
lemma P_unitary (hP : IsValidProxySet F P) : ∀ i, P i * (P i)ᴴ = 1 :=
  fun i => pauli_mul_ct (hP.1 i).1

omit hS in
lemma DD_acc (hP : IsValidProxySet F P) {D : Op n} (hD : D ∈ accDressings F) : DD F P D := by
  have hPu := P_unitary F h91 P hP
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m, rfl⟩
    · exact DD_dressing F h91 P hP hx
    · exact DD_smul F h91 P (DD_one F h91 P hPu) (by rw [mul_comm]; exact I_pow_star_mul m)
  | one => exact DD_one F h91 P hPu
  | mul x y _ _ hx hy => exact DD_mul F h91 P hPu hx hy

/-- Accumulated errors: products of data errors. -/
def AccE (E : Op n) : Prop := ∃ L : List (Op n), (∀ e ∈ L, e ∈ dataErrors F) ∧ E = L.prod

omit hS in
lemma error_unitary {E : Op n} (hE : E ∈ dataErrors F) : E * Eᴴ = 1 := by
  rcases hE with ⟨q, a, b, rfl⟩ | hE
  · exact pauli_mul_ct (isPauli_single q a b)
  · exact factor_unitary F hE.1

omit hS in
lemma accE_fix {E X : Op n} (hE : AccE F E) (hX : ∀ e ∈ dataErrors F, Fix e X) :
    Fix E X ∧ E * Eᴴ = 1 := by
  obtain ⟨L, hL, rfl⟩ := hE
  exact fix_prod L (fun e he => error_unitary F h91 (hL e he)) (fun e he => hX e (hL e he))

omit hS in
lemma accE_conj_gen (hP : IsValidProxySet F P) {E : Op n} (hE : AccE F E) (i : Fin n) :
    ∃ (τ : ℂ) (D : Op n), (τ = 1 ∨ τ = -1) ∧ DD F P D ∧ Eᴴ * F.gen i * E = τ • (D * F.gen i) := by
  have hPu := P_unitary F h91 P hP
  obtain ⟨L, hL, rfl⟩ := hE
  induction L with
  | nil => exact ⟨1, 1, Or.inl rfl, DD_one F h91 P hPu, by simp⟩
  | cons e L ih =>
    have hL' : ∀ x ∈ L, x ∈ dataErrors F := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have he := hL e List.mem_cons_self
    obtain ⟨τ, D, hτ, hD, e1⟩ := ih hL'
    obtain ⟨τ', D', hτ', hD', e2⟩ := error_conj_gen F h91 he i
    have hD'DD := DD_acc F h91 P hP hD'
    have heu := error_unitary F h91 he
    have heu' : eᴴ * e = 1 := mul_eq_one_comm.mp heu
    obtain ⟨σ, hσ, -, f2⟩ := good_fix_error F h91 hD'DD.1 he
    -- `eᴴ G e = τ' σ D'ᴴ G`
    have hσs : star σ = σ := by rcases hσ with rfl | rfl <;> simp
    have hτs : star τ' = τ' := by rcases hτ' with rfl | rfl <;> simp
    have e3 : eᴴ * F.gen i * e = (τ' * σ) • (D'ᴴ * F.gen i) := by
      have hG : F.gen i = eᴴ * (e * F.gen i * eᴴ) * e := by
        simp only [Matrix.mul_assoc, mcl' heu', heu', Matrix.mul_one]
      have h1 : eᴴ * (e * F.gen i * eᴴ) * e = τ' • ((eᴴ * D' * e) * (eᴴ * F.gen i * e)) := by
        rw [e2]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mcl heu]
      rw [f2, ← hG, Matrix.smul_mul, smul_smul] at h1
      -- h1 : G = (τ' σ) • (D' (eᴴ G e))
      have hD'u := hD'DD.1.1
      have hτσ : (τ' * σ) * (τ' * σ) = 1 := by
        rcases hτ' with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
      calc eᴴ * F.gen i * e = (τ' * σ) • (D'ᴴ * ((τ' * σ) • (D' * (eᴴ * F.gen i * e)))) := by
            rw [Matrix.mul_smul, smul_smul, hτσ, one_smul, ← Matrix.mul_assoc,
              mul_eq_one_comm.mp hD'u, Matrix.one_mul]
        _ = (τ' * σ) • (D'ᴴ * F.gen i) := by rw [← h1]
    obtain ⟨ρ, hρ, -, f3⟩ := (accE_fix F h91 (E := L.prod) ⟨L, hL', rfl⟩
      (X := D'ᴴ) (fun x hx => good_fix_error F h91 (DD_ct F h91 P hPu hD'DD).1 hx)).1
    have hLu := (accE_fix F h91 (E := L.prod) ⟨L, hL', rfl⟩ (X := 1)
      (fun x hx => fix_one (error_unitary F h91 hx))).2
    refine ⟨τ' * σ * ρ * τ, D'ᴴ * D, sign_mul (sign_mul (sign_mul hτ' hσ) hρ) hτ,
      DD_mul F h91 P hPu (DD_ct F h91 P hPu hD'DD) hD, ?_⟩
    rw [List.prod_cons, Matrix.conjTranspose_mul]
    calc L.prodᴴ * eᴴ * F.gen i * (e * L.prod) = L.prodᴴ * (eᴴ * F.gen i * e) * L.prod := by
          simp only [Matrix.mul_assoc]
      _ = (τ' * σ) • ((L.prodᴴ * D'ᴴ * L.prod) * (L.prodᴴ * F.gen i * L.prod)) := by
          rw [e3]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mcl hLu]
      _ = (τ' * σ * ρ * τ) • (D'ᴴ * D * F.gen i) := by
          rw [f3, e1]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1; ring

omit hS in
lemma effMeasuredOf_letter {M : Op n} {j : Fin n} (hM : M ∈ effMeasuredOf F j) :
    ∃ (σ : ℂ) (D : Op n), (σ = 1 ∨ σ = -1) ∧ D ∈ accDressings F ∧ M = σ • (D * F.gen j) := by
  obtain ⟨d, hd, rfl⟩ := hM
  have hdacc : ∀ k, d k ∈ accDressings F := by
    intro k
    rcases hd k with h | h
    · rw [h]; exact Submonoid.one_mem _
    · exact acc_mem_dressing F h91 h
  have hUf : ∀ k, (F.factors j).get k ∈ factorSet F := fun k => ⟨j, List.get_mem _ _⟩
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
  obtain ⟨σ, D, hσ, hD, e⟩ := key _ d (fun k => (F.factors j).get k) hdacc hUf
  rw [List.ofFn_get, ← F.gen_eq j] at e
  exact ⟨σ, D, hσ, hD, e⟩

omit hS in
lemma sign_star {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : σ * star σ = 1 := by
  rcases hσ with rfl | rfl <;> simp

omit hS in
lemma pivot_letter (hP : IsValidProxySet F P) {E M : Op n} {j : Fin n} (hE : AccE F E)
    (hM : M ∈ effMeasuredOf F j) : DD F P (Eᴴ * M * E * (F.gen j)ᴴ) := by
  have hPu := P_unitary F h91 P hP
  obtain ⟨σ, DM, hσ, hDM, rfl⟩ := effMeasuredOf_letter F h91 hM
  have hDMdd := DD_acc F h91 P hP hDM
  obtain ⟨⟨ρ, hρ, -, f2⟩, hEu⟩ := accE_fix F h91 hE (X := DM)
    (fun e he => good_fix_error F h91 hDMdd.1 he)
  obtain ⟨τ, DE, hτ, hDE, e1⟩ := accE_conj_gen F h91 P hP hE j
  have hGu := (gen_props F h91 j).1
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have e2 : Eᴴ * (σ • (DM * F.gen j)) * E * (F.gen j)ᴴ = (σ * ρ * τ) • (DM * DE) := by
    calc Eᴴ * (σ • (DM * F.gen j)) * E * (F.gen j)ᴴ
        = σ • ((Eᴴ * DM * E) * (Eᴴ * F.gen j * E) * (F.gen j)ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, mcl hEu]
      _ = (σ * ρ * τ) • (DM * DE) := by
          rw [f2, e1]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hGu, Matrix.mul_one]
          congr 1; ring
  rw [e2]
  exact DD_smul F h91 P (DD_mul F h91 P hPu hDMdd hDE)
    (sign_star F h91 (sign_mul (sign_mul hσ hρ) hτ))

omit h91 hS in
/-- The commutator of two letters `D X` and `D' Y`. -/
lemma letter_alg {X Y D D' K : Op n} (hX : X * Xᴴ = 1) (hY : Y * Yᴴ = 1) (hD : D * Dᴴ = 1)
    (hD' : D' * D'ᴴ = 1) {σ1 σ2 s : ℂ} (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (h1 : X * D' * Xᴴ = σ1 • D') (h2 : Y * D * Yᴴ = σ2 • D) (h3 : D * D' * Dᴴ = s • D')
    (hK : gcomm X Y = K) (hKD : Commute K D) (hKD' : Commute K D') :
    gcomm (D * X) (D' * Y) = (σ1 * σ2 * s) • K := by
  have hX' : Xᴴ * X = 1 := mul_eq_one_comm.mp hX
  have hY' : Yᴴ * Y = 1 := mul_eq_one_comm.mp hY
  have e1 : X * D' = σ1 • (D' * X) := by
    calc X * D' = X * D' * (Xᴴ * X) := by rw [hX', Matrix.mul_one]
      _ = (X * D' * Xᴴ) * X := by simp only [Matrix.mul_assoc]
      _ = σ1 • (D' * X) := by rw [h1, Matrix.smul_mul]
  have hσ2s : star σ2 = σ2 := by rcases hσ2 with rfl | rfl <;> simp
  have e2 : Dᴴ * Yᴴ = σ2 • (Yᴴ * Dᴴ) := by
    have h := congrArg Matrix.conjTranspose (show Y * D = σ2 • (D * Y) by
      calc Y * D = Y * D * (Yᴴ * Y) := by rw [hY', Matrix.mul_one]
        _ = (Y * D * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
        _ = σ2 • (D * Y) := by rw [h2, Matrix.smul_mul])
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hσ2s] at h
    exact h
  have hc1 : D' * K = K * D' := hKD'.eq.symm
  have hc2 : D * K = K * D := hKD.eq.symm
  calc gcomm (D * X) (D' * Y)
      = D * ((X * D') * (Y * (Xᴴ * ((Dᴴ * Yᴴ) * D'ᴴ)))) := by
        simp only [gcomm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (σ1 * σ2) • (D * (D' * (gcomm X Y * (Dᴴ * D'ᴴ)))) := by
        rw [e1, e2]
        simp only [gcomm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm σ2 σ1]
    _ = (σ1 * σ2) • (K * ((D * D' * Dᴴ) * D'ᴴ)) := by
        rw [hK]
        congr 1
        rw [← Matrix.mul_assoc D' K, hc1, Matrix.mul_assoc K, ← Matrix.mul_assoc D K, hc2]
        simp only [Matrix.mul_assoc]
    _ = (σ1 * σ2 * s) • K := by
        rw [h3, Matrix.smul_mul, hD', Matrix.mul_smul, Matrix.mul_one, smul_smul]

omit hS in
lemma DD_comm_sign {D D' : Op n} (hD : DD F P D) (hD' : DD F P D') :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D * D' * Dᴴ = s • D' := by
  obtain ⟨c, x, z, -, hc⟩ := pauli_of_signnorm hD'.1.1 hD'.1.2.1
  obtain ⟨s, hs, e⟩ := hD.1.2.1 (pauliXZ x z) ⟨0, x, z, by simp⟩
  refine ⟨s, hs, ?_⟩
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, e, smul_comm]

lemma letter_pair (hP : IsValidProxySet F P) {D D' : Op n} (hD : DD F P D) (hD' : DD F P D') (a b : Fin n) :
    ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧ gcomm (D * F.gen a) (D' * F.gen b) = μ • gcomm (F.gen a) (F.gen b) ∧
      gcomm (D * P a) (D' * P b) = μ • (1 : Op n) := by
  have hPu := P_unitary F h91 P hP
  obtain ⟨σ1, hσ1, g1, c1⟩ := good_gen_sign F h91 hD'.1 a
  obtain ⟨σ2, hσ2, g2, c2⟩ := good_gen_sign F h91 hD.1 b
  obtain ⟨s, hs, h3⟩ := DD_comm_sign F h91 P hD hD'
  have p1 : P a * D' * (P a)ᴴ = σ1 • D' := conj_of_gcomm hD'.1.1 (by rw [hD'.2.2 a, g1])
  have p2 : P b * D * (P b)ᴴ = σ2 • D := conj_of_gcomm hD.1.1 (by rw [hD.2.2 b, g2])
  refine ⟨σ1 * σ2 * s, sign_mul (sign_mul hσ1 hσ2) hs, ?_, ?_⟩
  · exact letter_alg (gen_props F h91 a).1 (gen_props F h91 b).1 hD.1.1 hD'.1.1 hσ2 c1 c2 h3 rfl
      (hD.2.1 a b) (hD'.2.1 a b)
  · exact letter_alg (hPu a) (hPu b) hD.1.1 hD'.1.1 hσ2 p1 p2 h3 (hP.2.2.1 a b)
      (Commute.one_left D) (Commute.one_left D')

lemma word_pair (hP : IsValidProxySet F P) {DA : Op n} (hA : DD F P DA) (j : Fin n) :
    ∀ L : List (Op n × Fin n), (∀ x ∈ L, DD F P x.1) →
      ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧ ∃ Lb : List (Fin n × Fin n),
        gcomm (DA * F.gen j) (L.map (fun x => x.1 * F.gen x.2)).prod =
          μ • (Lb.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod ∧
        gcomm (DA * P j) (L.map (fun x => x.1 * P x.2)).prod = μ • (1 : Op n) := by
  have hPu := P_unitary F h91 P hP
  have hAu := mul_unitary F h91 hA.1.1 (gen_props F h91 j).1
  have hAu' : (DA * F.gen j)ᴴ * (DA * F.gen j) = 1 := mul_eq_one_comm.mp hAu
  have hA'u := mul_unitary F h91 hA.1.1 (hPu j)
  have hA'u' : (DA * P j)ᴴ * (DA * P j) = 1 := mul_eq_one_comm.mp hA'u
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨1, Or.inl rfl, [], ?_, ?_⟩
    · simp only [List.map_nil, List.prod_nil, gcomm, Matrix.mul_one, Matrix.conjTranspose_one, hAu,
        one_smul]
    · simp only [List.map_nil, List.prod_nil, gcomm, Matrix.mul_one, Matrix.conjTranspose_one, hA'u,
        one_smul]
  | cons x L ih =>
    intro hL
    have hx := hL x List.mem_cons_self
    obtain ⟨μ2, hμ2, Lb, e1, e2⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    obtain ⟨μ1, hμ1, f1, f2⟩ := letter_pair F h91 ψ₀ hS P hP hA hx j x.2
    have hlu := mul_unitary F h91 hx.1.1 (gen_props F h91 x.2).1
    have hlu' : (x.1 * F.gen x.2)ᴴ * (x.1 * F.gen x.2) = 1 := mul_eq_one_comm.mp hlu
    have hl'u := mul_unitary F h91 hx.1.1 (hPu x.2)
    have hl'u' : (x.1 * P x.2)ᴴ * (x.1 * P x.2) = 1 := mul_eq_one_comm.mp hl'u
    refine ⟨μ1 * μ2, sign_mul hμ1 hμ2, (j, x.2) :: Lb, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, gcomm_mul_right hAu' hlu', f1, e1]
      have hcomm : Commute (x.1 * F.gen x.2) (Lb.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod := by
        apply Commute.list_prod_right
        intro y hy
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
        have h1 : Commute x.1 (gcomm (F.gen q.1) (F.gen q.2)) := (hx.2.1 q.1 q.2).symm
        have h2 : Commute (F.gen x.2) (gcomm (F.gen q.1) (F.gen q.2)) := by
          have e := gen_B F h91 ψ₀ hS x.2 q.1 q.2
          exact comm_of_conj_eq (gen_props F h91 x.2).1 e
        exact h1.mul_left h2
      have hconj : (x.1 * F.gen x.2) * (Lb.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod *
          (x.1 * F.gen x.2)ᴴ = (Lb.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod := by
        rw [hcomm.eq, Matrix.mul_assoc, hlu, Matrix.mul_one]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hconj, List.map_cons, List.prod_cons]
      rw [mul_comm μ2 μ1]
    · rw [List.map_cons, List.prod_cons, gcomm_mul_right hA'u' hl'u', f2, e2]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, Matrix.one_mul, hl'u]
      rw [mul_comm μ2 μ1]

lemma B_comm_A {E M : Op n} {j : Fin n} (hE : AccE F E) (hM : M ∈ effMeasuredOf F j) (a b : Fin n) :
    Commute (gcomm (F.gen a) (F.gen b)) (Eᴴ * M * E) := by
  obtain ⟨⟨σ, hσ, f1, f2⟩, hEu⟩ := accE_fix F h91 hE (X := gcomm (F.gen a) (F.gen b))
    (fun e he => error_fix_B F h91 he a b)
  have hEu' : Eᴴ * E = 1 := mul_eq_one_comm.mp hEu
  have hMB := M_comm_B F h91 ψ₀ hS (M := M) ⟨j, hM⟩ a b
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set B := gcomm (F.gen a) (F.gen b)
  have g1 : E * B = σ • (B * E) := by
    calc E * B = E * B * (Eᴴ * E) := by rw [hEu', Matrix.mul_one]
      _ = (E * B * Eᴴ) * E := by simp only [Matrix.mul_assoc]
      _ = σ • (B * E) := by rw [f1, Matrix.smul_mul]
  have g2 : Eᴴ * B = σ • (B * Eᴴ) := by
    calc Eᴴ * B = Eᴴ * B * (E * Eᴴ) := by rw [hEu, Matrix.mul_one]
      _ = (Eᴴ * B * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = σ • (B * Eᴴ) := by rw [f2, Matrix.smul_mul]
  show B * (Eᴴ * M * E) = Eᴴ * M * E * B
  symm
  calc Eᴴ * M * E * B = Eᴴ * M * (E * B) := by simp only [Matrix.mul_assoc]
    _ = σ • (Eᴴ * (M * B) * E) := by rw [g1]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = σ • ((Eᴴ * B) * M * E) := by rw [hMB]; simp only [Matrix.mul_assoc]
    _ = (σ * σ) • (B * (Eᴴ * M * E)) := by
        rw [g2]; simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = B * (Eᴴ * M * E) := by rw [hσ2, one_smul]

lemma frame_inv (hP : IsValidProxySet F P) {ψ : Vec n} {W : Fin n → FrameWord n} {E : Op n}
    (hR : FrameReach F ψ₀ ψ W E) :
    (∀ k, ((W k).coeff = 1 ∨ (W k).coeff = -1) ∧ ∀ x ∈ (W k).letters, DD F P x.1) ∧ AccE F E ∧
      ∀ a b, gcomm (F.gen a) (F.gen b) *ᵥ ψ = ψ := by
  have hPu := P_unitary F h91 P hP
  induction hR with
  | init =>
    refine ⟨fun k => ⟨Or.inl rfl, fun x hx => ?_⟩, ⟨[], by simp, by simp⟩, B_psi0 F ψ₀ hS⟩
    simp only [List.mem_singleton] at hx
    rw [hx]; exact DD_one F h91 P hPu
  | @error ψ W E E' _ hE' ih =>
    obtain ⟨hW, ⟨L, hL, rfl⟩, hB⟩ := ih
    refine ⟨hW, ⟨E' :: L, fun e he => ?_, by simp⟩, hB⟩
    rcases List.mem_cons.1 he with h | h
    · rw [h]; exact hE'
    · exact hL e h
  | @measRandom ψ W E M j p b _ hM _ _ _ ih =>
    obtain ⟨hW, hE, hB⟩ := ih
    refine ⟨fun k => ?_, hE, fun a b' => ?_⟩
    · simp only [framePivot]
      split_ifs with hk hanti
      · refine ⟨sgn_cases b, fun x hx => ?_⟩
        simp only [List.mem_singleton] at hx
        rw [hx]; exact pivot_letter F h91 P hP hE hM
      · refine ⟨sign_mul (hW k).1 (hW p).1, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with h | h
        · exact (hW k).2 x h
        · exact (hW p).2 x h
      · exact hW k
    · have hc := B_comm_A F h91 ψ₀ hS hE hM a b'
      have hPr : gcomm (F.gen a) (F.gen b') * proj b (Eᴴ * M * E) =
          proj b (Eᴴ * M * E) * gcomm (F.gen a) (F.gen b') := by
        simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.one_mul, hc.eq]
      simp only [postState, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPr]
      rw [← Matrix.mulVec_mulVec, hB a b']
  | @measOther ψ W E M j b _ hM _ _ _ ih =>
    obtain ⟨hW, hE, hB⟩ := ih
    refine ⟨hW, hE, fun a b' => ?_⟩
    have hc := B_comm_A F h91 ψ₀ hS hE hM a b'
    have hPr : gcomm (F.gen a) (F.gen b') * proj b (Eᴴ * M * E) =
        proj b (Eᴴ * M * E) * gcomm (F.gen a) (F.gen b') := by
      simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, hc.eq]
    simp only [postState, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPr]
    rw [← Matrix.mulVec_mulVec, hB a b']

end Proxy

end L2

end B1P

open B1P in
theorem solution {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hA : Admissible F Q) (hψ₀ : IsUnitVec ψ₀) (hst : ∀ j, F.gen j *ᵥ ψ₀ = ψ₀)
    (P : Fin n → Op n) (hP : IsValidProxySet F P)
    {ψ : Vec n} {W : Fin n → FrameWord n} {E : Op n} (hR : FrameReach F ψ₀ ψ W E)
    (j : Fin n) (M : Op n) (hM : M ∈ effMeasuredOf F j) (hMh : Mᴴ = M) :
    ∀ k : Fin n, ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧
      gcomm (Eᴴ * M * E) ((W k).op F) *ᵥ ψ = μ • ψ ∧
      gcomm (proxyOp F P E M j) ((W k).proxy P) = μ • (1 : Op n) := by
  intro k
  have hS : StandingSetting F ψ₀ := ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hψ₀, hst⟩
  have h91 := hA.2.2.2.1
  obtain ⟨hW, hE, hB⟩ := frame_inv F h91 ψ₀ hS P hP hR
  have hDA := pivot_letter F h91 P hP hE hM
  obtain ⟨μ, hμ, Lb, e1, e2⟩ := word_pair F h91 ψ₀ hS P hP hDA j (W k).letters (hW k).2
  refine ⟨μ, hμ, ?_, ?_⟩
  · have hGu' : (F.gen j)ᴴ * F.gen j = 1 := mul_eq_one_comm.mp (gen_props F h91 j).1
    have hAeq : Eᴴ * M * E = (Eᴴ * M * E * (F.gen j)ᴴ) * F.gen j := by
      rw [Matrix.mul_assoc _ (F.gen j)ᴴ, hGu', Matrix.mul_one]
    have hprod : (Lb.map (fun p => gcomm (F.gen p.1) (F.gen p.2))).prod *ᵥ ψ = ψ := by
      clear e1 e2
      induction Lb with
      | nil => simp
      | cons q Lb ih => rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, hB]
    unfold FrameWord.op
    rw [hAeq, gcomm_smul_right (hW k).1, e1, Matrix.smul_mulVec, hprod]
  · unfold proxyOp FrameWord.proxy
    rw [gcomm_smul_right (hW k).1, e2]
