-- Prove2me | solution 1 for OptLindbladSim.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:59:03.260429+00:00
-- url     : https://prove2.me/submissions/569ba878-e80f-4072-931e-3b614af85c2d

import Definitions.hex_26.hex_af.Def_OptLindbladSim_LocalTransducer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L31Aux

lemma Mmat_unitary (κ β : ℝ) : (Mmat κ β)ᴴ * Mmat κ β = 1 := by
  have hμ : (0 : ℝ) < 1 + κ ^ 2 + β ^ 2 := by positivity
  have hμ' : (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hμ.ne'
  have hD1 : (1 + (κ : ℂ) ^ 2 * 2 + (κ : ℂ) ^ 2 * (β : ℂ) ^ 2 * 2 + (κ : ℂ) ^ 4 + (β : ℂ) ^ 2 * 2 +
      (β : ℂ) ^ 4) ≠ 0 := by
    have e : (1 + (κ : ℂ) ^ 2 * 2 + (κ : ℂ) ^ 2 * (β : ℂ) ^ 2 * 2 + (κ : ℂ) ^ 4 + (β : ℂ) ^ 2 * 2 +
      (β : ℂ) ^ 4) = (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ 2 := by ring
    rw [e]; exact pow_ne_zero 2 hμ'
  have hD2 : (1 + (β : ℂ) ^ 2 * 2 + (β : ℂ) ^ 2 * (κ : ℂ) ^ 2 * 2 + (β : ℂ) ^ 4 + (κ : ℂ) ^ 2 * 2 +
      (κ : ℂ) ^ 4) ≠ 0 := by
    have e : (1 + (β : ℂ) ^ 2 * 2 + (β : ℂ) ^ 2 * (κ : ℂ) ^ 2 * 2 + (β : ℂ) ^ 4 + (κ : ℂ) ^ 2 * 2 +
      (κ : ℂ) ^ 4) = (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ 2 := by ring
    rw [e]; exact pow_ne_zero 2 hμ'
  ext r c
  fin_cases r <;> fin_cases c <;>
  simp only [Mmat, muP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.reduceFinMk,
    Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_mul, map_neg, map_ofNat, map_inv₀, map_add, map_sub, map_one, map_pow,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
  simp only [Fin.reduceEq, if_true, if_false, eq_self_iff_true] <;>
  field_simp <;>
  ring_nf <;>
  (try simp only [Complex.I_sq, Complex.I_pow_four]) <;>
  (try ring_nf) <;>
  (try (field_simp; ring))

variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ}

/-- The three core input components of `v` at the system index `x`. -/
def coreVec (oH : AH) (oB : AB) (v : Loc AH AB ι m → ℂ) (x : ι) : Fin 3 → ℂ :=
  ![v (.inl (0, x)), v (.inr (.inl (oH, x))), v (.inr (.inr (.inr (oB, 0, x))))]

lemma Gvec_E (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) (k : Lab m) (x : ι) :
    Gvec oH oB κ β v (.inl (k, x)) =
      if k = 0 then (Mmat κ β *ᵥ coreVec oH oB v x) 0 else v (.inr (.inr (.inl (oB, k, x)))) := by
  simp only [Gvec, Matrix.mulVec, dotProduct, coreVec]
  split_ifs
  · exact Finset.sum_congr rfl (fun c _ => by fin_cases c <;> rfl)
  · rfl

lemma Gvec_H (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) (a : AH) (x : ι) :
    Gvec oH oB κ β v (.inr (.inl (a, x))) =
      if a = oH then (Mmat κ β *ᵥ coreVec oH oB v x) 1 else Complex.I * v (.inr (.inl (a, x))) := by
  simp only [Gvec, Matrix.mulVec, dotProduct, coreVec]
  split_ifs
  · exact Finset.sum_congr rfl (fun c _ => by fin_cases c <;> rfl)
  · rfl

lemma Gvec_Z (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) (b : AB) (f : Lab m) (x : ι) :
    Gvec oH oB κ β v (.inr (.inr (.inl (b, f, x)))) =
      if b = oB ∧ f = 0 then (Mmat κ β *ᵥ coreVec oH oB v x) 2
      else -v (.inr (.inr (.inr (b, f, x)))) := by
  simp only [Gvec, Matrix.mulVec, dotProduct, coreVec]
  split_ifs
  · exact Finset.sum_congr rfl (fun c _ => by fin_cases c <;> rfl)
  · rfl

lemma Gvec_B (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) (b : AB) (f : Lab m) (x : ι) :
    Gvec oH oB κ β v (.inr (.inr (.inr (b, f, x)))) =
      if b = oB ∧ f ≠ 0 then v (.inl (f, x)) else v (.inr (.inr (.inl (b, f, x)))) := by
  simp only [Gvec]

lemma Gvec_add (oH : AH) (oB : AB) (κ β : ℝ) (v w : Loc AH AB ι m → ℂ) :
    Gvec oH oB κ β (v + w) = Gvec oH oB κ β v + Gvec oH oB κ β w := by
  funext o
  rcases o with ⟨k, x⟩ | ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  · simp only [Gvec_E, Pi.add_apply]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · rfl
  · simp only [Gvec_H, Pi.add_apply]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · ring
  · simp only [Gvec_Z, Pi.add_apply]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · ring
  · simp only [Gvec_B, Pi.add_apply]
    split_ifs <;> rfl

lemma Gvec_smul (oH : AH) (oB : AB) (κ β : ℝ) (c : ℂ) (v : Loc AH AB ι m → ℂ) :
    Gvec oH oB κ β (c • v) = c • Gvec oH oB κ β v := by
  funext o
  rcases o with ⟨k, x⟩ | ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  · simp only [Gvec_E, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · rfl
  · simp only [Gvec_H, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · ring
  · simp only [Gvec_Z, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp [coreVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · ring
  · simp only [Gvec_B, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl

/-- `G` as a linear map. -/
noncomputable def Glin (oH : AH) (oB : AB) (κ β : ℝ) : (Loc AH AB ι m → ℂ) →ₗ[ℂ] (Loc AH AB ι m → ℂ) where
  toFun := Gvec oH oB κ β
  map_add' := Gvec_add oH oB κ β
  map_smul' := Gvec_smul oH oB κ β

lemma Gmat_eq (oH : AH) (oB : AB) (κ β : ℝ) :
    Gmat (ι := ι) (m := m) oH oB κ β = LinearMap.toMatrix' (Glin oH oB κ β) := by
  ext o i
  rw [LinearMap.toMatrix'_apply]
  rfl

lemma Gmat_mulVec (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) :
    Gmat (ι := ι) (m := m) oH oB κ β *ᵥ v = Gvec oH oB κ β v := by
  rw [Gmat_eq, LinearMap.toMatrix'_mulVec]
  rfl

lemma Gmat_mul_apply {n : Type} [Fintype n] (oH : AH) (oB : AB) (κ β : ℝ)
    (X : Matrix (Loc AH AB ι m) n ℂ) (o : Loc AH AB ι m) (y : n) :
    (Gmat (ι := ι) (m := m) oH oB κ β * X) o y = Gvec oH oB κ β (fun i => X i y) o := by
  rw [← Gmat_mulVec]
  rfl

lemma core_inner (κ β : ℝ) (c c' : Fin 3 → ℂ) :
    ∑ r, star ((Mmat κ β *ᵥ c) r) * (Mmat κ β *ᵥ c') r = ∑ r, star (c r) * c' r := by
  have h := Mmat_unitary κ β
  have e1 : ∑ r, star ((Mmat κ β *ᵥ c) r) * (Mmat κ β *ᵥ c') r =
      star (Mmat κ β *ᵥ c) ⬝ᵥ (Mmat κ β *ᵥ c') := rfl
  have e2 : ∑ r, star (c r) * c' r = star c ⬝ᵥ c' := rfl
  rw [e1, e2, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h,
    Matrix.vecMul_one]

section Split

variable {α β' : Type} [Fintype α] [Fintype β'] [DecidableEq α] [DecidableEq β']

lemma split1 (a0 : α) (X : ι → ℂ) (F : α → ι → ℂ) :
    ∑ k, ∑ x, (if k = a0 then X x else F k x) =
      ∑ x, X x + ∑ k, ∑ x, (if k = a0 then 0 else F k x) := by
  have h : ∀ k x, (if k = a0 then X x else F k x) =
      (if k = a0 then X x else 0) + (if k = a0 then 0 else F k x) := by
    intro k x; split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma split1' (a0 : α) (F : α → ι → ℂ) :
    ∑ k, ∑ x, F k x = ∑ x, F a0 x + ∑ k, ∑ x, (if k = a0 then 0 else F k x) := by
  rw [← split1]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · rw [h]
  · rfl

lemma split2 (b0 : α) (f0 : β') (X : ι → ℂ) (F : α → β' → ι → ℂ) :
    ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f = f0 then X x else F b f x) =
      ∑ x, X x + ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f = f0 then 0 else F b f x) := by
  have h : ∀ b f x, (if b = b0 ∧ f = f0 then X x else F b f x) =
      (if b = b0 ∧ f = f0 then X x else 0) + (if b = b0 ∧ f = f0 then 0 else F b f x) := by
    intro b f x; split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single b0]
  · rw [Finset.sum_eq_single f0]
    · simp
    · intro f _ hf; simp [hf]
    · simp
  · intro b _ hb; simp [hb]
  · simp

lemma split2' (b0 : α) (f0 : β') (F : α → β' → ι → ℂ) :
    ∑ b, ∑ f, ∑ x, F b f x =
      ∑ x, F b0 f0 x + ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f = f0 then 0 else F b f x) := by
  rw [← split2]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro f _
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

lemma split3 (b0 : α) (f0 : β') (E Z : α → β' → ι → ℂ) :
    ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f ≠ f0 then E b f x else Z b f x) =
      ∑ f, ∑ x, (if f = f0 then 0 else E b0 f x) +
        ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f ≠ f0 then 0 else Z b f x) := by
  have h : ∀ b f x, (if b = b0 ∧ f ≠ f0 then E b f x else Z b f x) =
      (if b = b0 ∧ f ≠ f0 then E b f x else 0) + (if b = b0 ∧ f ≠ f0 then 0 else Z b f x) := by
    intro b f x; split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single b0]
  · apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro x _
    by_cases hf : f = f0
    · simp [hf]
    · simp [hf]
  · intro b _ hb; simp [hb]
  · simp

lemma split3' (b0 : α) (f0 : β') (Z : α → β' → ι → ℂ) :
    ∑ b, ∑ f, ∑ x, Z b f x =
      ∑ f, ∑ x, (if f = f0 then 0 else Z b0 f x) +
        ∑ b, ∑ f, ∑ x, (if b = b0 ∧ f ≠ f0 then 0 else Z b f x) := by
  rw [← split3 b0 f0 (fun _ f x => Z b0 f x) Z]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro f _
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · rw [h.1]
  · rfl

end Split

lemma star_ite_mul (c : Prop) [Decidable c] (A B A' B' : ℂ) :
    star (if c then A else B) * (if c then A' else B') = if c then star A * A' else star B * B' := by
  split_ifs <;> rfl

lemma Gvec_inner (oH : AH) (oB : AB) (κ β : ℝ) (v w : Loc AH AB ι m → ℂ) :
    ∑ o, star (Gvec oH oB κ β v o) * Gvec oH oB κ β w o = ∑ o, star (v o) * w o := by
  have hI : ∀ u u' : ℂ, star (Complex.I * u) * (Complex.I * u') = star u * u' := by
    intro u u'
    rw [star_mul', Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hN : ∀ u u' : ℂ, star (-u) * (-u') = star u * u' := by
    intro u u'; rw [star_neg]; ring
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Gvec_E, Gvec_H, Gvec_Z, Gvec_B,
    star_ite_mul, hI, hN]
  rw [split1 (0 : Lab m), split1 oH, split2 oB (0 : Lab m), split3 oB (0 : Lab m)]
  rw [split1' (0 : Lab m) (fun k x => star (v (.inl (k, x))) * w (.inl (k, x))),
    split1' oH (fun a x => star (v (.inr (.inl (a, x)))) * w (.inr (.inl (a, x)))),
    split3' oB (0 : Lab m) (fun b f x => star (v (.inr (.inr (.inl (b, f, x))))) *
      w (.inr (.inr (.inl (b, f, x))))),
    split2' oB (0 : Lab m) (fun b f x => star (v (.inr (.inr (.inr (b, f, x))))) *
      w (.inr (.inr (.inr (b, f, x)))))]
  have hcore : ∑ x, star ((Mmat κ β *ᵥ coreVec oH oB v x) 0) * (Mmat κ β *ᵥ coreVec oH oB w x) 0 +
      ∑ x, star ((Mmat κ β *ᵥ coreVec oH oB v x) 1) * (Mmat κ β *ᵥ coreVec oH oB w x) 1 +
      ∑ x, star ((Mmat κ β *ᵥ coreVec oH oB v x) 2) * (Mmat κ β *ᵥ coreVec oH oB w x) 2 =
      ∑ x, star (v (.inl (0, x))) * w (.inl (0, x)) +
      ∑ x, star (v (.inr (.inl (oH, x)))) * w (.inr (.inl (oH, x))) +
      ∑ x, star (v (.inr (.inr (.inr (oB, 0, x))))) * w (.inr (.inr (.inr (oB, 0, x)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have := core_inner κ β (coreVec oH oB v x) (coreVec oH oB w x)
    simp only [Fin.sum_univ_three] at this
    rw [this]
    simp [coreVec]
  linear_combination hcore

lemma Gmat_unitary (oH : AH) (oB : AB) (κ β : ℝ) :
    unitary (Gmat (ι := ι) (m := m) oH oB κ β) := by
  have h1 : (Gmat (ι := ι) (m := m) oH oB κ β)ᴴ * Gmat (ι := ι) (m := m) oH oB κ β = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Gmat, Matrix.of_apply]
    rw [Gvec_inner oH oB κ β (Pi.single i 1) (Pi.single j 1)]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    · rw [Matrix.one_apply_ne hij]
      apply Finset.sum_eq_zero
      intro o _
      by_cases hoi : o = i
      · subst hoi; simp [Pi.single_apply, Ne.symm hij]
      · simp [Pi.single_apply, hoi]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-! ### Part B: the transducer identity -/

lemma omega_fromRows_H {n : Type} [Fintype n] (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (A : Matrix (AH × ι) n ℂ) (B C : Matrix (AB × Lab m × ι) n ℂ) (q : AH × ι) (y : n) :
    (omega UH UB * Matrix.fromRows A (Matrix.fromRows B C)) (.inl q) y = (UH * A) q y := by
  simp [omega, Matrix.mul_apply, Fintype.sum_sum_type]

lemma omega_fromRows_Z {n : Type} [Fintype n] (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (A : Matrix (AH × ι) n ℂ) (B C : Matrix (AB × Lab m × ι) n ℂ) (p : AB × Lab m × ι) (y : n) :
    (omega UH UB * Matrix.fromRows A (Matrix.fromRows B C)) (.inr (.inl p)) y = (UB * B) p y := by
  simp [omega, Matrix.mul_apply, Fintype.sum_sum_type]

lemma omega_fromRows_B {n : Type} [Fintype n] (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (A : Matrix (AH × ι) n ℂ) (B C : Matrix (AB × Lab m × ι) n ℂ) (p : AB × Lab m × ι) (y : n) :
    (omega UH UB * Matrix.fromRows A (Matrix.fromRows B C)) (.inr (.inr p)) y = (UBᴴ * C) p y := by
  simp [omega, Matrix.mul_apply, Fintype.sum_sum_type]

lemma zH_mul_apply (oH : AH) (R : Op ι) (a : AH) (x y : ι) :
    (zeroH (ι := ι) oH * R) (a, x) y = if a = oH then R x y else 0 := by
  by_cases ha : a = oH
  · subst ha
    simp [Matrix.mul_apply, zeroH, Fintype.sum_prod_type]
  · simp [Matrix.mul_apply, zeroH, ha]

lemma zBE_mul_apply (oB : AB) (R : Op ι) (b : AB) (f : Lab m) (x y : ι) :
    (zeroBE (ι := ι) (m := m) oB * R) (b, f, x) y = if b = oB ∧ f = 0 then R x y else 0 := by
  by_cases h : b = oB ∧ f = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.mul_apply, zeroBE, Fintype.sum_prod_type]
  · rw [if_neg h]
    simp only [Matrix.mul_apply, zeroBE]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (fun hh => h ⟨hh.1, hh.2.1⟩), zero_mul]

lemma zBT_mul_apply (oB : AB) (X : Matrix (Lab m × ι) ι ℂ) (R : Op ι) (b : AB) (f : Lab m)
    (x y : ι) :
    (zeroBTensor (ι := ι) (m := m) oB X * R) (b, f, x) y = if b = oB then (X * R) (f, x) y else 0 := by
  by_cases h : b = oB
  · subst h; simp [Matrix.mul_apply, zeroBTensor]
  · simp [Matrix.mul_apply, zeroBTensor, h]

lemma projZeroL_mul_apply (oB : AB) {n : Type} [Fintype n] (Y : Matrix (AB × Lab m × ι) n ℂ)
    (b : AB) (f : Lab m) (x : ι) (y : n) :
    (projZeroL (ι := ι) (m := m) oB * Y) (b, f, x) y = if b = oB ∧ f ≠ 0 then Y (b, f, x) y else 0 := by
  simp only [Matrix.mul_apply, projZeroL]
  by_cases h : b = oB ∧ f ≠ 0
  · rw [if_pos h, Finset.sum_eq_single (b, f, x)]
    · rw [if_pos ⟨rfl, h⟩, one_mul]
    · intro z _ hz; rw [if_neg (fun hh => hz hh.1.symm), zero_mul]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg, zero_mul]
    rintro ⟨rfl, h2⟩
    exact h h2

lemma stackB_mul_zero (L : Fin m → Op ι) (R : Op ι) (x y : ι) : (stackB L * R) (0, x) y = 0 := by
  simp [Matrix.mul_apply, stackB]

lemma E1 (oH : AH) (αH : ℝ) (UH : Op (AH × ι)) (H : Op ι)
    (hblk : ∀ x y, UH (oH, x) (oH, y) = H x y / αH) (R : Op ι) (x y : ι) :
    (UH * (zeroH (ι := ι) oH * R)) (oH, x) y = (H * R) x y / αH := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [zH_mul_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single oH]
  · simp only [if_true]
    rw [Matrix.mul_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    rw [hblk]
    ring
  · intro b _ hb; simp [hb]
  · simp

lemma E2 (oB : AB) (αB : ℝ) (UB : Op (AB × Lab m × ι)) (L : Fin m → Op ι)
    (hj : ∀ (k : Lab m) (x y : ι), k ≠ 0 → UB (oB, k, x) (oB, 0, y) = stackB L (k, x) y / αB)
    (R : Op ι) (k : Lab m) (hk : k ≠ 0) (x y : ι) :
    (UB * (zeroBE (ι := ι) (m := m) oB * R)) (oB, k, x) y = (stackB L * R) (k, x) y / αB := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, zBE_mul_apply, mul_ite, mul_zero, ite_and]
  rw [Finset.sum_eq_single oB]
  · rw [Finset.sum_eq_single 0]
    · simp only [if_true]
      rw [Matrix.mul_apply, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      rw [hj k x z hk]
      ring
    · intro f _ hf; simp [hf]
    · simp
  · intro b _ hb; simp [hb]
  · simp

lemma E3 (oB : AB) (αB : ℝ) (hαB : 0 < αB) (UB : Op (AB × Lab m × ι)) (L : Fin m → Op ι)
    (hj : ∀ (k : Lab m) (x y : ι), k ≠ 0 → UB (oB, k, x) (oB, 0, y) = stackB L (k, x) y / αB)
    (R : Op ι) (x y : ι) :
    (UBᴴ * (zeroBTensor (ι := ι) (m := m) oB (((αB : ℂ)⁻¹) • stackB L) * R)) (oB, 0, x) y =
      ((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2 := by
  have hα : (αB : ℂ) ≠ 0 := by exact_mod_cast hαB.ne'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, zBT_mul_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single oB]
  · simp only [if_true]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hf : f = 0
    · subst hf
      simp [Matrix.mul_apply, stackB]
    · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hj f z x hf, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, star_div₀]
      have : star (αB : ℂ) = αB := by rw [Complex.star_def, Complex.conj_ofReal]
      rw [this]
      field_simp
  · intro b _ hb; simp [hb]
  · simp

lemma M3 (oB : AB) (αB : ℝ) (UB : Op (AB × Lab m × ι)) (L : Fin m → Op ι)
    (hj : ∀ (k : Lab m) (x y : ι), k ≠ 0 → UB (oB, k, x) (oB, 0, y) = stackB L (k, x) y / αB)
    (R : Op ι) :
    projZeroL (ι := ι) (m := m) oB * (UB * (zeroBE (ι := ι) (m := m) oB * R)) =
      zeroBTensor (ι := ι) (m := m) oB (((αB : ℂ)⁻¹) • stackB L) * R := by
  ext ⟨b, f, x⟩ y
  rw [projZeroL_mul_apply, zBT_mul_apply]
  by_cases hb : b = oB
  · subst hb
    by_cases hf : f = 0
    · subst hf
      simp [Matrix.smul_mul, stackB_mul_zero]
    · rw [if_pos ⟨rfl, hf⟩, if_pos rfl, E2 b αB UB L hj R f hf x y, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul]
      ring
  · rw [if_neg (fun h => hb h.1), if_neg hb]

/-- `K + K† = B†B`. -/
lemma Kop_add_conj (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    Kop H L + (Kop H L)ᴴ = (stackB L)ᴴ * stackB L := by
  unfold Kop
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hI, h2]
  module

lemma det_ne_zero (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    (1 + (t : ℂ) • Kop H L).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  set A := 1 + (t : ℂ) • Kop H L with hA
  have hsum : A + Aᴴ = 1 + 1 + (t : ℂ) • ((stackB L)ᴴ * stackB L) := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, ← Kop_add_conj H L hH]
    module
  have hpd : (A + Aᴴ).PosDef := by
    rw [hsum]
    refine Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.add Matrix.PosDef.one) ?_
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast ht)
  have h0 : star v ⬝ᵥ ((A + Aᴴ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, hAv, dotProduct_zero, zero_add,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hAv, star_zero,
      zero_dotProduct]
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [h0] at hpos
  exact lt_irrefl _ hpos

lemma herm_of_blk (oH : AH) (αH : ℝ) (hαH : 0 < αH) (UH : Op (AH × ι)) (H : Op ι)
    (hUHh : UH.IsHermitian) (hblk : ∀ x y, UH (oH, x) (oH, y) = H x y / αH) : H.IsHermitian := by
  ext x y
  have hα : (αH : ℂ) ≠ 0 := by exact_mod_cast hαH.ne'
  have h3 : star (UH (oH, y) (oH, x)) = UH (oH, x) (oH, y) := by
    have := congrFun (congrFun hUHh (oH, x)) (oH, y)
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : H y x = αH * UH (oH, y) (oH, x) := by rw [hblk y x]; field_simp
  have e2 : H x y = αH * UH (oH, x) (oH, y) := by rw [hblk x y]; field_simp
  rw [Matrix.conjTranspose_apply, e1, e2, star_mul', h3, Complex.star_def, Complex.conj_ofReal]

lemma partB (oH : AH) (oB : AB) (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    Gmat oH oB (kappa δ αH) (betaP δ αB) *
        Matrix.fromRows zeroE (omega UH UB * gammaMap oH oB δ αH αB H L UH UB) =
      Matrix.fromRows (Wdel δ H L) (gammaMap oH oB δ αH αB H L UH UB) := by
  obtain ⟨hUHh, hUH2, hblk⟩ := hUH
  obtain ⟨⟨hUB1, hUB2⟩, hj⟩ := hUB
  have hH : H.IsHermitian := herm_of_blk oH αH hαH UH H hUHh hblk
  have hαH' : (αH : ℂ) ≠ 0 := by exact_mod_cast hαH.ne'
  have hαB' : (αB : ℂ) ≠ 0 := by exact_mod_cast hαB.ne'
  set κ := kappa δ αH with hκ
  set β := betaP δ αB with hβ
  set R := Rdel δ H L with hRdef
  set s : ℂ := ((δ / 2 : ℝ) : ℂ) with hs
  set K := Kop H L with hK
  set Bb : Matrix (Lab m × ι) ι ℂ := ((αB : ℂ)⁻¹) • stackB L with hBb
  have hκ2 : (κ : ℂ) ^ 2 = δ * αH / 2 := by
    rw [hκ, kappa, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hβd : (β : ℂ) = (Real.sqrt δ : ℂ) * αB / 2 := by rw [hβ, betaP]; push_cast; ring
  have hβ2 : (β : ℂ) ^ 2 = δ * αB ^ 2 / 4 := by
    rw [hβd]
    have : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = δ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hδ]
    linear_combination (αB : ℂ) ^ 2 / 4 * this
  have hdet := det_ne_zero H L hH (δ / 2) (by positivity)
  have hAR : (1 + s • K) * R = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  -- entries of `R` and `K R`
  have hone : ∀ x y : ι, (if x = y then (1 : ℂ) else 0) = R x y + s * (K * R) x y := by
    intro x y
    have := congrFun (congrFun hAR x) y
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] at this
    rw [this]
  have hKR : ∀ x y : ι, s * (K * R) x y = Complex.I * (κ : ℂ) ^ 2 * ((H * R) x y / αH) +
      (β : ℂ) ^ 2 * (((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2) := by
    intro x y
    rw [hK, Kop, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mul_assoc, hκ2, hβ2,
      hs]
    field_simp
    push_cast
    ring
  have hN : ∀ x y : ι, Ndel δ H L x y = R x y - s * (K * R) x y := by
    intro x y
    simp only [Ndel, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    rfl
  have hW0 : ∀ x y : ι, Wdel δ H L (0, x) y = R x y - s * (K * R) x y := by
    intro x y
    simp [Wdel, Jdel, Matrix.mul_apply, stackB, hN]
  have hWk : ∀ (k : Lab m) (x y : ι), k ≠ 0 →
      Wdel δ H L (k, x) y = (Real.sqrt δ : ℂ) * (stackB L * R) (k, x) y := by
    intro k x y hk
    simp only [Wdel, Jdel, if_neg hk, zero_add, Matrix.smul_apply, smul_eq_mul]
    rfl
  -- the blocks of `γ`
  have hγ : gammaMap oH oB δ αH αB H L UH UB = Matrix.fromRows
      ((κ : ℂ) • ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)))
      (Matrix.fromRows ((β : ℂ) • ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R))
        ((β : ℂ) • ((1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R)))) :=
    rfl
  have hgH : (1 + Complex.I • UH) * (zeroH (ι := ι) oH * R) =
      zeroH (ι := ι) oH * R + Complex.I • (UH * (zeroH (ι := ι) oH * R)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hUgH : UH * ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)) =
      UH * (zeroH (ι := ι) oH * R) + Complex.I • (zeroH (ι := ι) oH * R) := by
    rw [hgH, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc UH UH, hUH2, Matrix.one_mul]
  have hgZ : (zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R =
      zeroBE (ι := ι) (m := m) oB * R + UBᴴ * (zeroBTensor oB Bb * R) := by
    rw [Matrix.add_mul, Matrix.mul_assoc]
  have hUgZ : UB * ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R) =
      UB * (zeroBE (ι := ι) (m := m) oB * R) + zeroBTensor oB Bb * R := by
    rw [hgZ, Matrix.mul_add, ← Matrix.mul_assoc UB UBᴴ, hUB2, Matrix.one_mul]
  have hgB : (1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R) =
      UB * (zeroBE (ι := ι) (m := m) oB * R) - zeroBTensor oB Bb * R := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc, M3 oB αB UB L hj R]
  have hUgB : UBᴴ * ((1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R)) =
      zeroBE (ι := ι) (m := m) oB * R - UBᴴ * (zeroBTensor oB Bb * R) := by
    rw [hgB, Matrix.mul_sub, ← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul]
  have hμ : ((1 + muP κ β : ℝ) : ℂ) = 1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2 := by
    rw [muP]; push_cast; ring
  have hμ0 : (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + κ ^ 2 + β ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hM : ∀ (r c : Fin 3), Mmat κ β r c = (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2)⁻¹ *
      (!![((1 - muP κ β : ℝ) : ℂ), -2 * Complex.I * κ, 2 * β;
       2 * κ, Complex.I * ((1 - κ ^ 2 + β ^ 2 : ℝ) : ℂ), 2 * κ * β;
       2 * β, -2 * Complex.I * κ * β, ((-1 - κ ^ 2 + β ^ 2 : ℝ) : ℂ)] r c) := by
    intro r c
    rw [Mmat, Matrix.smul_apply, smul_eq_mul, hμ]
  have hE3 : ∀ x y : ι, (UBᴴ * (zeroBTensor (ι := ι) (m := m) oB Bb * R)) (oB, 0, x) y =
      ((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2 := fun x y => E3 oB αB hαB UB L hj R x y
  have hE2 : ∀ (k : Lab m), k ≠ 0 → ∀ x y : ι,
      (UB * (zeroBE (ι := ι) (m := m) oB * R)) (oB, k, x) y = (stackB L * R) (k, x) y / αB :=
    fun k hk x y => E2 oB αB UB L hj R k hk x y
  have hBbR : ∀ (f : Lab m) (x y : ι), (Bb * R) (f, x) y = (stackB L * R) (f, x) y / αB := by
    intro f x y
    rw [hBb, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    field_simp
  rw [hγ]
  ext o y
  erw [Gmat_mul_apply]
  rcases o with ⟨k, x⟩ | ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  · rw [Gvec_E, Matrix.fromRows_apply_inl]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, hW0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coreVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, omega_fromRows_H, omega_fromRows_B,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hUgH, hUgB, Matrix.add_apply,
        Matrix.sub_apply, zH_mul_apply, zBE_mul_apply, E1 oH αH UH H hblk, hE3,
        if_true, and_self, hM, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, zeroE, true_and, muP, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hone x y, hKR x y]
      generalize (H * R) x y / (αH : ℂ) = hb
      generalize ((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2 = qb
      generalize R x y = r
      push_cast
      field_simp
      ring_nf
      (try simp only [Complex.I_sq])
      (try ring_nf)
    · rw [if_neg hk, hWk k x y hk]
      simp only [Matrix.fromRows_apply_inr, omega_fromRows_Z, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul, hUgZ, Matrix.add_apply, hE2 k hk, zBT_mul_apply, if_true, hBbR]
      rw [hβd]
      field_simp
      ring
  · rw [Gvec_H]
    simp only [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl]
    by_cases ha : a = oH
    · subst ha
      rw [if_pos rfl]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coreVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, omega_fromRows_H, omega_fromRows_B,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hUgH, hUgB, Matrix.add_apply,
        Matrix.sub_apply, zH_mul_apply, zBE_mul_apply, E1 a αH UH H hblk, hE3,
        if_true, and_self, hM, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, zeroE, true_and, muP, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      simp only [hgH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zH_mul_apply, if_true,
        E1 a αH UH H hblk]
      rw [hone x y, hKR x y]
      generalize (H * R) x y / (αH : ℂ) = hb
      generalize ((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2 = qb
      generalize R x y = r
      push_cast
      field_simp
      ring_nf
      (try simp only [Complex.I_sq])
      (try ring_nf)
    · rw [if_neg ha]
      simp only [Matrix.fromRows_apply_inr, omega_fromRows_H, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul, hUgH, Matrix.add_apply, zH_mul_apply, if_neg ha]
      simp only [hgH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zH_mul_apply, if_neg ha]
      ring
  · rw [Gvec_Z]
    simp only [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl]
    by_cases h : b = oB ∧ f = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coreVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, omega_fromRows_H, omega_fromRows_B,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hUgH, hUgB, hgZ, Matrix.add_apply,
        Matrix.sub_apply, zH_mul_apply, zBE_mul_apply, E1 oH αH UH H hblk, hE3,
        if_true, and_self, hM, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, zeroE, true_and, muP, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hone x y, hKR x y]
      generalize (H * R) x y / (αH : ℂ) = hb
      generalize ((stackB L)ᴴ * (stackB L * R)) x y / (αB : ℂ) ^ 2 = qb
      generalize R x y = r
      push_cast
      field_simp
      ring_nf
      (try simp only [Complex.I_sq])
      (try ring_nf)
    · rw [if_neg h]
      simp only [Matrix.fromRows_apply_inr, omega_fromRows_B, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul, hUgB, hgZ, Matrix.add_apply, Matrix.sub_apply, zBE_mul_apply, if_neg h]
      ring
  · rw [Gvec_B]
    simp only [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl]
    by_cases h : b = oB ∧ f ≠ 0
    · rw [if_pos h]
      obtain ⟨rfl, hf⟩ := h
      simp only [Matrix.fromRows_apply_inl, zeroE, if_neg (show ¬(f = 0 ∧ x = y) from
        fun hh => hf hh.1), Matrix.smul_apply, smul_eq_mul, hgB, Matrix.sub_apply, hE2 f hf,
        zBT_mul_apply, if_true, hBbR]
      ring
    · rw [if_neg h]
      have hz : (zeroBTensor (ι := ι) (m := m) oB Bb * R) (b, f, x) y = 0 := by
        rw [zBT_mul_apply]
        by_cases hb : b = oB
        · have hf : f = 0 := by
            by_contra hf
            exact h ⟨hb, hf⟩
          rw [if_pos hb, hf, hBbR, stackB_mul_zero, zero_div]
        · rw [if_neg hb]
      simp only [Matrix.fromRows_apply_inr, omega_fromRows_Z, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul, hUgZ, hgB, Matrix.add_apply, Matrix.sub_apply, hz]
      ring

/-! ### Part C: `γ†γ ⪯ αδ I` -/

lemma fromRows_gram {a b n : Type} [Fintype a] [Fintype b] [Fintype n]
    (A : Matrix a n ℂ) (B : Matrix b n ℂ) :
    (Matrix.fromRows A B)ᴴ * Matrix.fromRows A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

lemma zH_gram (oH : AH) : (zeroH (ι := ι) oH)ᴴ * zeroH (ι := ι) oH = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, zeroH]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single oH]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    · intro c _ hc; simp [hc]
    · simp
  · rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : c = oH ∧ z = a
    · rw [if_pos h1, if_neg (fun h2 => hab (h1.2.symm.trans h2.2))]; simp
    · rw [if_neg h1]; simp

lemma zBE_gram (oB : AB) : (zeroBE (ι := ι) (m := m) oB)ᴴ * zeroBE (ι := ι) (m := m) oB = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zeroBE]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single (oB, 0, a)]
    · simp [Matrix.one_apply]
    · intro z _ hz
      rw [if_neg]; · simp
      rintro ⟨h1, h2, h3⟩
      exact hz (by rw [← h1, ← h2, ← h3])
    · simp
  · rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : z.1 = oB ∧ z.2.1 = 0 ∧ z.2.2 = a
    · rw [if_pos h1, if_neg (fun h2 => hab (h1.2.2.symm.trans h2.2.2))]; simp
    · rw [if_neg h1]; simp

lemma zBT_gram (oB : AB) (X : Matrix (Lab m × ι) ι ℂ) :
    (zeroBTensor (ι := ι) (m := m) oB X)ᴴ * zeroBTensor (ι := ι) (m := m) oB X = Xᴴ * X := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zeroBTensor, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single oB]
  · simp [Fintype.sum_prod_type]
  · intro c _ hc; simp [hc]
  · simp

lemma projZeroL_herm (oB : AB) : (projZeroL (ι := ι) (m := m) oB)ᴴ = projZeroL (ι := ι) (m := m) oB := by
  ext a b
  simp only [Matrix.conjTranspose_apply, projZeroL]
  by_cases h : b = a ∧ b.1 = oB ∧ b.2.1 ≠ 0
  · obtain ⟨rfl, h2⟩ := h
    simp [h2]
  · rw [if_neg h, star_zero, if_neg]
    rintro ⟨rfl, h2⟩
    exact h ⟨rfl, h2⟩

lemma projZeroL_idem (oB : AB) :
    projZeroL (ι := ι) (m := m) oB * projZeroL (ι := ι) (m := m) oB = projZeroL (ι := ι) (m := m) oB := by
  ext ⟨b, f, x⟩ y
  rw [projZeroL_mul_apply]
  by_cases h : b = oB ∧ f ≠ 0
  · rw [if_pos h]
  · rw [if_neg h]
    simp only [projZeroL]
    rw [if_neg]
    rintro ⟨-, h2⟩
    exact h h2

lemma smul_gram {a n : Type} [Fintype a] (c : ℝ) (A : Matrix a n ℂ) :
    ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) = ((c ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring_nf

lemma partC (oH : AH) (oB : AB) (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    (((alphaTot αH αB * δ : ℝ) : ℂ) • (1 : Op ι) -
      (gammaMap oH oB δ αH αB H L UH UB)ᴴ * gammaMap oH oB δ αH αB H L UH UB).PosSemidef := by
  obtain ⟨hUHh, hUH2, hblk⟩ := hUH
  obtain ⟨⟨hUB1, hUB2⟩, hj⟩ := hUB
  have hH : H.IsHermitian := herm_of_blk oH αH hαH UH H hUHh hblk
  set κ := kappa δ αH with hκ
  set β := betaP δ αB with hβ
  set R := Rdel δ H L with hRdef
  set s : ℝ := δ / 2 with hs
  set K := Kop H L with hK
  set Bb : Matrix (Lab m × ι) ι ℂ := ((αB : ℂ)⁻¹) • stackB L with hBb
  have hκ2 : κ ^ 2 = δ * αH / 2 := by
    rw [hκ, kappa, Real.sq_sqrt (by positivity)]
  have hβ2 : β ^ 2 = δ * αB ^ 2 / 4 := by
    rw [hβ, betaP, div_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hαδ : alphaTot αH αB * δ = 2 * κ ^ 2 + 4 * β ^ 2 := by
    rw [hκ2, hβ2, alphaTot]; ring
  have hdet := det_ne_zero H L hH (δ / 2) (by positivity)
  have hAR : (1 + (s : ℂ) • K) * R = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  set P := zeroBE (ι := ι) (m := m) oB * R with hP
  set Q := zeroBTensor (ι := ι) (m := m) oB Bb * R with hQ
  set Y := UB * P with hY
  set Pr := projZeroL (ι := ι) (m := m) oB with hPr
  have hPrY : Pr * Y = Q := M3 oB αB UB L hj R
  have hPrh : Prᴴ = Pr := projZeroL_herm oB
  have hPr2 : Pr * Pr = Pr := projZeroL_idem oB
  have hPP : Pᴴ * P = Rᴴ * R := by
    rw [hP, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (zeroBE (ι := ι) (m := m) oB)ᴴ, zBE_gram, Matrix.one_mul]
  have hYY : Yᴴ * Y = Rᴴ * R := by
    rw [hY, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UBᴴ, hUB1,
      Matrix.one_mul, hPP]
  have hYQ : Yᴴ * Q = Qᴴ * Q := by
    rw [← hPrY, Matrix.conjTranspose_mul Pr Y, hPrh, Matrix.mul_assoc Yᴴ Pr (Pr * Y),
      ← Matrix.mul_assoc Pr Pr Y, hPr2]
  have hQY : Qᴴ * Y = Qᴴ * Q := by
    rw [← hPrY, Matrix.conjTranspose_mul Pr Y, hPrh, ← Matrix.mul_assoc (Yᴴ * Pr) Pr Y,
      Matrix.mul_assoc Yᴴ Pr Pr, hPr2]
  have hQQ : Qᴴ * Q = Rᴴ * (Bbᴴ * Bb) * R := by
    rw [hQ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (zeroBTensor (ι := ι) (m := m) oB Bb)ᴴ, zBT_gram]
    simp only [Matrix.mul_assoc]
  -- the three blocks of `γ`
  have hCH : (1 + Complex.I • UH)ᴴ * (1 + Complex.I • UH) = (2 : ℂ) • (1 : Op (AH × ι)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hUHh.eq,
      Complex.star_def, Complex.conj_I]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hUH2, smul_add]
    have hI1 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hI2 : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    simp only [hI1, hI2, one_smul]
    module
  have hgH : ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R))ᴴ *
      ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)) = (2 : ℂ) • (Rᴴ * R) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Complex.I • UH)ᴴ, hCH,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (zeroH (ι := ι) oH)ᴴ, zH_gram, Matrix.one_mul]
  have hgZ : ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R)ᴴ *
      ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R) =
      Rᴴ * R + (3 : ℂ) • (Qᴴ * Q) := by
    have e : (zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R = P + UBᴴ * Q := by
      rw [Matrix.add_mul, Matrix.mul_assoc]
    rw [e, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.conjTranspose_mul UBᴴ Q, Matrix.conjTranspose_conjTranspose, hPP]
    have e1 : Pᴴ * (UBᴴ * Q) = Yᴴ * Q := by
      rw [hY, Matrix.conjTranspose_mul UB P, Matrix.mul_assoc]
    have e2 : Qᴴ * UB * P = Qᴴ * Y := by rw [hY, Matrix.mul_assoc]
    have e3 : Qᴴ * UB * (UBᴴ * Q) = Qᴴ * Q := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc UB, hUB2, Matrix.one_mul]
    rw [e1, e2, e3, hYQ, hQY]
    module
  have hgB : ((1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R))ᴴ *
      ((1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R)) =
      Rᴴ * R - Qᴴ * Q := by
    have e : (1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R) =
        Y - Q := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc, hPrY]
    rw [e, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hYY, hYQ,
      hQY]
    abel
  have hγγ : (gammaMap oH oB δ αH αB H L UH UB)ᴴ * gammaMap oH oB δ αH αB H L UH UB =
      Rᴴ * (((2 * κ ^ 2 + 2 * β ^ 2 : ℝ) : ℂ) • (1 : Op ι) + ((2 * β ^ 2 : ℝ) : ℂ) • (Bbᴴ * Bb)) * R := by
    show (Matrix.fromRows ((κ : ℂ) • ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)))
      (Matrix.fromRows ((β : ℂ) • ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R))
        ((β : ℂ) • ((1 - projZeroL (ι := ι) (m := m) oB) * UB *
          (zeroBE (ι := ι) (m := m) oB * R)))))ᴴ *
      Matrix.fromRows ((κ : ℂ) • ((1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)))
      (Matrix.fromRows ((β : ℂ) • ((zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bb) * R))
        ((β : ℂ) • ((1 - projZeroL (ι := ι) (m := m) oB) * UB *
          (zeroBE (ι := ι) (m := m) oB * R)))) = _
    rw [fromRows_gram, fromRows_gram, smul_gram, smul_gram, smul_gram, hgH, hgZ, hgB, hQQ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_sub, Matrix.mul_sub, Matrix.sub_mul]
    push_cast
    module
  -- `I = R† A† A R` with `A = 1 + (δ/2) K`
  set A := 1 + (s : ℂ) • K with hA
  have h1 : (1 : Op ι) = Rᴴ * (Aᴴ * A) * R := by
    have e : (A * R)ᴴ * (A * R) = 1 := by rw [hAR, Matrix.conjTranspose_one, Matrix.one_mul]
    rw [← e, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hAA : Aᴴ * A = 1 + (s : ℂ) • ((stackB L)ᴴ * stackB L) + ((s ^ 2 : ℝ) : ℂ) • (Kᴴ * K) := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, ← Kop_add_conj H L hH]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_add]
    push_cast
    module
  -- `1 - B̄†B̄ = Z†Z`
  set Y0 := UB * zeroBE (ι := ι) (m := m) oB with hY0
  set Z := (1 - Pr) * Y0 with hZ
  have hY0Y0 : Y0ᴴ * Y0 = 1 := by
    rw [hY0, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UBᴴ, hUB1,
      Matrix.one_mul, zBE_gram]
  have hPrY0 : Pr * Y0 = zeroBTensor (ι := ι) (m := m) oB Bb := by
    have := M3 oB αB UB L hj (1 : Op ι)
    simp only [Matrix.mul_one] at this
    exact this
  have hZZ : Zᴴ * Z = 1 - Bbᴴ * Bb := by
    have e1 : (1 - Pr)ᴴ * (1 - Pr) = 1 - Pr := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPrh, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPr2]
      abel
    have e2 : Y0ᴴ * Pr * Y0 = Bbᴴ * Bb := by
      rw [← zBT_gram oB Bb, ← hPrY0, Matrix.conjTranspose_mul Pr Y0, hPrh,
        ← Matrix.mul_assoc (Y0ᴴ * Pr) Pr Y0, Matrix.mul_assoc Y0ᴴ Pr Pr, hPr2]
    rw [hZ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Pr)ᴴ, e1,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hY0Y0, ← Matrix.mul_assoc, e2]
  -- the final factorization
  set M : Op ι := ((2 * β ^ 2 : ℝ) : ℂ) • (Zᴴ * Z) +
    ((alphaTot αH αB * δ * s : ℝ) : ℂ) • ((stackB L)ᴴ * stackB L) +
    ((alphaTot αH αB * δ * s ^ 2 : ℝ) : ℂ) • (Kᴴ * K) with hM
  have hfin : ((alphaTot αH αB * δ : ℝ) : ℂ) • (1 : Op ι) -
      (gammaMap oH oB δ αH αB H L UH UB)ᴴ * gammaMap oH oB δ αH αB H L UH UB = Rᴴ * M * R := by
    have e1 : ((alphaTot αH αB * δ : ℝ) : ℂ) • (1 : Op ι) =
        Rᴴ * (((alphaTot αH αB * δ : ℝ) : ℂ) • (Aᴴ * A)) * R := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← h1]
    rw [e1, hγγ, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    rw [hM, hAA, hZZ, hαδ]
    push_cast
    module
  rw [hfin]
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  have hαpos : 0 ≤ alphaTot αH αB := by unfold alphaTot; positivity
  have c1 : (0 : ℂ) ≤ ((2 * β ^ 2 : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ 2 * β ^ 2)
  have c2 : (0 : ℂ) ≤ ((alphaTot αH αB * δ * s : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ alphaTot αH αB * δ * s := by rw [hs]; positivity
    exact_mod_cast this
  have c3 : (0 : ℂ) ≤ ((alphaTot αH αB * δ * s ^ 2 : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ alphaTot αH αB * δ * s ^ 2 := by positivity
    exact_mod_cast this
  rw [hM]
  exact (((Matrix.posSemidef_conjTranspose_mul_self Z).smul c1).add
    ((Matrix.posSemidef_conjTranspose_mul_self (stackB L)).smul c2)).add
    ((Matrix.posSemidef_conjTranspose_mul_self K).smul c3)
end L31Aux

open L31Aux in
/-- Lemma 3.1 (One-query transducer for a rational step), arXiv:2609.18757v2, p. 15, with the
explicit witnesses of its proof: the unitary `G` of (53), which depends only on `κ, β` of (40), and
for every `H`, `B` and oracle pair satisfying (4)-(5) the catalyst `γ` of (44) satisfy
`G((|0⟩_E ⊗ ψ) ⊕ Ωγψ) = W_δψ ⊕ γψ` for every `ψ` (42) and `γ†γ ⪯ αδ I` (43). -/
theorem solution {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (oH : AH) (oB : AB)
    (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB) :
    unitary (Gmat (ι := ι) (m := m) oH oB (kappa δ αH) (betaP δ αB)) ∧
    ∀ (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)),
      IsHermBlockEnc oH αH UH H → IsJumpEnc oB αB UB L →
      Gmat oH oB (kappa δ αH) (betaP δ αB) *
          Matrix.fromRows zeroE (omega UH UB * gammaMap oH oB δ αH αB H L UH UB) =
        Matrix.fromRows (Wdel δ H L) (gammaMap oH oB δ αH αB H L UH UB) ∧
      (((alphaTot αH αB * δ : ℝ) : ℂ) • (1 : Op ι) -
        (gammaMap oH oB δ αH αB H L UH UB)ᴴ * gammaMap oH oB δ αH αB H L UH UB).PosSemidef :=
  ⟨Gmat_unitary oH oB _ _, fun H L UH UB hUH hUB =>
    ⟨partB oH oB δ αH αB hδ hαH hαB H L UH UB hUH hUB,
      partC oH oB δ αH αB hδ hαH hαB H L UH UB hUH hUB⟩⟩
