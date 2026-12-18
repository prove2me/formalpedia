-- Prove2me | solution 1 for XORFullTilt.Hardness.robust_product
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:58.962098+00:00
-- url     : https://prove2.me/submissions/5825108f-1197-4406-8c19-69e7adbc0129

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame
import Theorems.hex_d2.hex_32.Thm_XORFullTilt_Hardness_quantum_cubes

open Matrix Kronecker

namespace RPaux

open XORFullTilt.Hardness
open scoped MatrixOrder ComplexOrder

variable {d e : ℕ}

lemma born_add_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ + P₂) Q = born ψ P₁ Q + born ψ P₂ Q := by
  simp only [born, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_add_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ + Q₂) = born ψ P Q₁ + born ψ P Q₂ := by
  simp only [born, Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_sub_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ - P₂) Q = born ψ P₁ Q - born ψ P₂ Q := by
  have := born_add_left ψ (P₁ - P₂) P₂ Q
  rw [sub_add_cancel] at this
  linarith

lemma born_sub_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ - Q₂) = born ψ P Q₁ - born ψ P Q₂ := by
  have := born_add_right ψ P (Q₁ - Q₂) Q₂
  rw [sub_add_cancel] at this
  linarith

lemma born_zero_left (ψ : State d e) (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ 0 Q = 0 := by
  simp [born]

lemma born_one_one (ψ : State d e) : born ψ 1 1 = 1 := by
  simp only [born, Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  have : star ψ.vec ⬝ᵥ ψ.vec = ((∑ i, Complex.normSq (ψ.vec i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma born_nonneg (ψ : State d e) {P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin e) (Fin e) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ born ψ P Q := by
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma effect_psd {A : Type} [Fintype A] (P : Measurement A d) (a : A) :
    (effect P a).PosSemidef := by
  have h : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ (P.mats a).val := P.nonneg a
  exact Matrix.nonneg_iff_posSemidef.mp h

lemma effect_sum_bool (P : Measurement Bool d) : effect P true + effect P false = 1 := by
  have h := congrArg Subtype.val P.normalized
  simp only [Fintype.sum_bool] at h
  simpa [effect] using h

/-! ### Observables and their contraction property -/

lemma obs_herm (P : Measurement Bool d) : (observable P).IsHermitian := by
  unfold observable
  exact (effect_psd P false).isHermitian.sub (effect_psd P true).isHermitian

/-! ### Vector form -/

/-- `⟨A, B⟩_ψ = Re ⟨(A ⊗ 1)ψ, (1 ⊗ B)ψ⟩` for Hermitian `A`. -/
lemma born_eq_inner (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ)
    (hA : A.IsHermitian) :
    born ψ A B = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma born_sq_left_eq (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    born ψ (A * A) 1 = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one]

lemma born_sq_right_eq (ψ : State d e) (B : Matrix (Fin e) (Fin e) ℂ) (hB : B.IsHermitian) :
    born ψ 1 (B * B) = (star (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hB.eq, ← mul_kronecker_mul, Matrix.mul_one]

/-- The sign pattern of the cube games: `+1` on the diagonal, `−1` off it. -/
def sgn (x y : Fin 4) : ℝ := if x = y then 1 else -1

/-! ### Value identities -/

lemma xor_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide ((a ^^ b) = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ (observable P) (observable Q) := by
  have h1 := born_one_one ψ
  rw [← effect_sum_bool P, ← effect_sum_bool Q, born_add_left, born_add_right,
    born_add_right] at h1
  have h2 : born ψ (observable P) (observable Q) =
      born ψ (effect P false) (effect Q false) - born ψ (effect P false) (effect Q true) -
        (born ψ (effect P true) (effect Q false) - born ψ (effect P true) (effect Q true)) := by
    simp only [observable, born_sub_left, born_sub_right]; ring
  rw [h2]
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma tilt_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide (b = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ 1 (observable Q) := by
  have hP : ∀ Q' : Matrix (Fin e) (Fin e) ℂ,
      born ψ (effect P true) Q' + born ψ (effect P false) Q' = born ψ 1 Q' := by
    intro Q'; rw [← born_add_left, effect_sum_bool]
  have h1 := born_one_one ψ
  rw [← effect_sum_bool Q, born_add_right] at h1
  have h2 : born ψ 1 (observable Q) =
      born ψ 1 (effect Q false) - born ψ 1 (effect Q true) := by
    simp only [observable, born_sub_right]
  rw [h2]
  have e1 := hP (effect Q true)
  have e2 := hP (effect Q false)
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma sgn_eq (x y : Fin 4) : (if decide (x ≠ y) then (-1 : ℝ) else 1) = sgn x y := by
  by_cases h : x = y <;> simp [sgn, h]

/-- Alice's effective observables in the tilted cube game (`1` at the ignored question). -/
noncomputable def tiltObs (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) (x : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  if x = 0 then 1 else observable (S.alice x)

lemma tilted_value (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue tiltedCube.game S = 1 / 2 + (1 / 32) *
      ∑ x, ∑ y, sgn x y * born S.state (tiltObs S x) (observable (S.bob y)) := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  unfold strategyValue
  simp only [hμ, hD, mul_assoc, ← Finset.mul_sum]
  have hterm : ∀ x y, ∑ a, ∑ b,
      (if decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) = true then (1 : ℝ) else 0) *
        born S.state (effect (S.alice x) a) (effect (S.bob y) b) =
      1 / 2 + sgn x y / 2 * born S.state (tiltObs S x) (observable (S.bob y)) := by
    intro x y
    by_cases hx : x = 0
    · simp only [hx, if_true, tiltObs]
      rw [tilt_term, sgn_eq]
    · simp only [hx, if_false, tiltObs]
      rw [xor_term, sgn_eq]
  simp only [hterm, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  rw [mul_add]
  congr 1
  · norm_num
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring



/-! ### Linear algebra helpers -/

lemma born_smul_left (ψ : State d e) (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) : born ψ ((c : ℂ) • A) B = c * born ψ A B := by
  simp only [born, Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

lemma born_sum_left (ψ : State d e) {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin e) ℂ) :
    born ψ (∑ i ∈ s, A i) Q = ∑ i ∈ s, born ψ (A i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [born_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, born_add_left, Finset.sum_insert ha, ih]

/-- `(X ⊗ 1)ψ`. -/
noncomputable def Lv (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin e → ℂ :=
  (X ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec

/-- `(1 ⊗ Y)ψ`. -/
noncomputable def Rv (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) : Fin d × Fin e → ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Y) *ᵥ ψ.vec

/-- Real inner product. -/
noncomputable def ip (u v : Fin d × Fin e → ℂ) : ℝ := (star u ⬝ᵥ v).re

lemma ip_comm (u v : Fin d × Fin e → ℂ) : ip u v = ip v u := by
  simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma ip_add_left (u v w : Fin d × Fin e → ℂ) : ip (u + v) w = ip u w + ip v w := by
  simp [ip, star_add, add_dotProduct]

lemma ip_add_right (u v w : Fin d × Fin e → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp [ip, dotProduct_add]

lemma ip_sub_left (u v w : Fin d × Fin e → ℂ) : ip (u - v) w = ip u w - ip v w := by
  simp [ip, star_sub, sub_dotProduct]

lemma ip_sub_right (u v w : Fin d × Fin e → ℂ) : ip u (v - w) = ip u v - ip u w := by
  simp [ip, dotProduct_sub]

lemma ip_smul_left (c : ℝ) (u v : Fin d × Fin e → ℂ) : ip ((c : ℂ) • u) v = c * ip u v := by
  simp [ip, star_smul, smul_dotProduct, Complex.re_ofReal_mul]

lemma ip_smul_right (c : ℝ) (u v : Fin d × Fin e → ℂ) : ip u ((c : ℂ) • v) = c * ip u v := by
  simp [ip, dotProduct_smul, Complex.re_ofReal_mul]

lemma ip_self_nonneg (u : Fin d × Fin e → ℂ) : 0 ≤ ip u u := by
  simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]

lemma ip_self_eq_zero (u : Fin d × Fin e → ℂ) (h : ip u u = 0) : u = 0 := by
  have h' : star u ⬝ᵥ u = 0 := by
    have hre : (star u ⬝ᵥ u).re = 0 := h
    have him : (star u ⬝ᵥ u).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      refine Finset.sum_eq_zero fun i _ => ?_
      ring
    exact Complex.ext hre him
  exact dotProduct_star_self_eq_zero.mp h'

/-- Norms of `(X ⊗ 1)ψ`. -/
lemma ip_Lv (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) :
    ip (Lv ψ X) (Lv ψ X) = born ψ (Xᴴ * X) 1 := by
  rw [ip, Lv, born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

lemma Lv_add (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X + Y) = Lv ψ X + Lv ψ Y := by
  simp [Lv, Matrix.add_kronecker, Matrix.add_mulVec]

lemma Lv_sub (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X - Y) = Lv ψ X - Lv ψ Y := by
  have h := Lv_add ψ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma Lv_smul (ψ : State d e) (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (c • X) = c • Lv ψ X := by
  simp [Lv, Matrix.smul_kronecker, Matrix.smul_mulVec]

lemma Lv_one (ψ : State d e) : Lv ψ 1 = ψ.vec := by
  simp [Lv, Matrix.one_kronecker_one]

lemma Rv_one (ψ : State d e) : Rv ψ 1 = ψ.vec := by
  simp [Rv, Matrix.one_kronecker_one]

lemma Rv_add (ψ : State d e) (X Y : Matrix (Fin e) (Fin e) ℂ) :
    Rv ψ (X + Y) = Rv ψ X + Rv ψ Y := by
  simp [Rv, Matrix.kronecker_add, Matrix.add_mulVec]

lemma Rv_sub (ψ : State d e) (X Y : Matrix (Fin e) (Fin e) ℂ) :
    Rv ψ (X - Y) = Rv ψ X - Rv ψ Y := by
  have h := Rv_add ψ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma Lv_mul (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X * Y) = (X ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ Lv ψ Y := by
  rw [Lv, Lv, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]


lemma ip_Rv (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) :
    ip (Rv ψ Y) (Rv ψ Y) = born ψ 1 (Yᴴ * Y) := by
  rw [ip, Rv, born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

lemma Lv_apply (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (k : Fin e) :
    Lv ψ X (i, k) = ∑ j, X i j * ψ.vec (j, k) := by
  simp only [Lv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma Rv_apply (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) (i : Fin d) (k : Fin e) :
    Rv ψ Y (i, k) = ∑ l, Y k l * ψ.vec (i, l) := by
  simp only [Rv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]

/-! ### The optimal strategy -/

section main

variable (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)

/-- Bob's observables. -/
noncomputable def Bo (y : Fin 4) : Matrix (Fin e) (Fin e) ℂ := observable (S.bob y)

/-- `T_y = Σ_x s_{xy} A_x`. -/
noncomputable def Tm (y : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ x, ((sgn x y : ℝ) : ℂ) • tiltObs S x

lemma tilt_herm (x : Fin 4) : (tiltObs S x).IsHermitian := by
  unfold tiltObs; split_ifs
  · exact isHermitian_one
  · exact obs_herm _

lemma Tm_herm (y : Fin 4) : (Tm S y).IsHermitian := by
  unfold Tm Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, (tilt_herm S x).eq, Complex.star_def, Complex.conj_ofReal]

lemma tilt_sq (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (x : Fin 4) : tiltObs S x * tiltObs S x = 1 := by
  unfold tiltObs; split_ifs
  · exact Matrix.one_mul 1
  · have h := hA x
    rwa [show star (observable (S.alice x)) = observable (S.alice x) from (obs_herm _).eq] at h

lemma bob_sq (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Bo S y * Bo S y = 1 := by
  have h := hB y
  rwa [show star (observable (S.bob y)) = observable (S.bob y) from (obs_herm _).eq] at h

lemma value_T : strategyValue tiltedCube.game S =
    1 / 2 + (1 / 32) * ∑ y, born S.state (Tm S y) (Bo S y) := by
  rw [tilted_value]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Tm, born_sum_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [born_smul_left, Bo]

lemma sgn_orth (x x' : Fin 4) :
    ∑ y, sgn x y * sgn x' y = if x = x' then 4 else 0 := by
  fin_cases x <;> fin_cases x' <;> simp [sgn, Fin.sum_univ_four] <;> norm_num

lemma sum_Tsq (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1) :
    ∑ y, Tm S y * Tm S y = ((16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : ∀ y, Tm S y * Tm S y = ∑ x, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) •
      (tiltObs S x * tiltObs S x') := by
    intro y
    rw [Tm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [smul_mul_smul_comm, Complex.ofReal_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x, ∑ y, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) • (tiltObs S x * tiltObs S x') =
      ((4 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, sgn_orth]
    rw [Finset.sum_eq_single x]
    · simp [tilt_sq S hA x]
    · intro x' _ hx'; simp [Ne.symm hx']
    · simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

lemma sum_norm_tau (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1) :
    ∑ y, ip (Lv S.state (Tm S y)) (Lv S.state (Tm S y)) = 16 := by
  simp only [ip_Lv, (Tm_herm S _).eq]
  rw [← born_sum_left, sum_Tsq S hA, born_smul_left, born_one_one, mul_one]

lemma norm_beta (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    ip (Rv S.state (Bo S y)) (Rv S.state (Bo S y)) = 1 := by
  rw [ip_Rv, show (Bo S y)ᴴ = Bo S y from (obs_herm (S.bob y)).eq, bob_sq S hB, born_one_one]

lemma cross (y : Fin 4) :
    ip (Rv S.state (Bo S y)) (Lv S.state (Tm S y)) = born S.state (Tm S y) (Bo S y) := by
  rw [born_eq_inner _ _ _ (Tm_herm S y), ip_comm]
  rfl

/-- Equality in the sum-of-squares bound: `(T_y ⊗ 1)ψ = 2(1 ⊗ B_y)ψ`. -/
lemma tau_eq (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Lv S.state (Tm S y) = ((2 : ℝ) : ℂ) • Rv S.state (Bo S y) := by
  have hv := value_T S
  rw [hoptimal, quantum_cubes.1] at hv
  have hsum : ∑ y, born S.state (Tm S y) (Bo S y) = 8 := by linarith
  have hexp : ∀ y, ip (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y))
      (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y)) =
      4 * ip (Rv S.state (Bo S y)) (Rv S.state (Bo S y)) -
        4 * born S.state (Tm S y) (Bo S y) +
        ip (Lv S.state (Tm S y)) (Lv S.state (Tm S y)) := by
    intro y
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_left, ip_smul_right,
      ip_smul_right, ip_comm (Lv S.state (Tm S y)) (Rv S.state (Bo S y)), cross]
    ring
  have htot : ∑ y, ip (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y))
      (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y)) = 0 := by
    simp only [hexp, norm_beta S hB, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_norm_tau S hA, hsum]
    simp
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ip_self_nonneg _).1 htot y
    (Finset.mem_univ y)
  have := ip_self_eq_zero _ hz
  rw [sub_eq_zero] at this
  exact this.symm

/-- `T_y² ψ = 4ψ`. -/
lemma Tsq_psi (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Lv S.state (Tm S y * Tm S y) = ((4 : ℝ) : ℂ) • S.state.vec := by
  have ht := tau_eq S hoptimal hA hB y
  have hcomm : (Tm S y ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) *
        (Tm S y ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [Lv_mul, ht, mulVec_smul, Rv, mulVec_mulVec, hcomm, ← mulVec_mulVec]
  change ((2 : ℝ) : ℂ) • (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) *ᵥ Lv S.state (Tm S y)) = _
  rw [ht, mulVec_smul, Rv, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, bob_sq S hB,
    Matrix.one_kronecker_one, Matrix.one_mulVec, smul_smul]
  norm_num

lemma Tm0 : Tm S 0 = 1 - observable (S.alice 1) - observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm1 : Tm S 1 = -1 + observable (S.alice 1) - observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm2 : Tm S 2 = -1 - observable (S.alice 1) + observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm3 : Tm S 3 = -1 - observable (S.alice 1) - observable (S.alice 2) +
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma parallelogram (u w z : Fin d × Fin e → ℂ) (hu : ip u u = 1) (hw : ip w w = 1)
    (hz : ip z z = 1) (h : u + w = ((2 : ℝ) : ℂ) • z) : u = z ∧ w = z := by
  have h1 : ip (u + w) (u + w) = 4 := by
    rw [h, ip_smul_left, ip_smul_right, hz]; norm_num
  rw [ip_add_left, ip_add_right, ip_add_right, hu, hw, ip_comm w u] at h1
  have h2 : ip (u - w) (u - w) = 0 := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, hu, hw, ip_comm w u]; linarith
  have huw := ip_self_eq_zero _ h2
  rw [sub_eq_zero] at huw
  subst huw
  have h3 : ((2 : ℝ) : ℂ) • u = ((2 : ℝ) : ℂ) • z := by
    rw [← h]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  have h4 : u = z := by
    have := congrArg (fun v => ((1 / 2 : ℝ) : ℂ) • v) h3
    simp only [smul_smul, ← Complex.ofReal_mul] at this
    norm_num at this
    exact this
  exact ⟨h4, h4⟩

end main


/-! ### Norms of vectors -/

section norms

variable {N : Type} [Fintype N]

lemma vn_sq (v : N → ℂ) : vectorNorm v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold vectorNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma vn_nonneg (v : N → ℂ) : 0 ≤ vectorNorm v := Real.sqrt_nonneg _

lemma re_dot_le (x y : N → ℂ) : (star x ⬝ᵥ y).re ≤ vectorNorm x * vectorNorm y := by
  have h1 : (star x ⬝ᵥ y).re ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (star (x i) * y i).re ≤ ‖star (x i) * y i‖ := Complex.re_le_norm _
      _ = ‖x i‖ * ‖y i‖ := by rw [norm_mul, norm_star]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  have e : ∀ z : N → ℂ, Real.sqrt (∑ i, ‖z i‖ ^ 2) = vectorNorm z := by
    intro z; unfold vectorNorm; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm]
  rw [e, e] at h2
  exact h1.trans h2

lemma vn_add_le (u w : N → ℂ) : vectorNorm (u + w) ≤ vectorNorm u + vectorNorm w := by
  have hsq : vectorNorm (u + w) ^ 2 ≤ (vectorNorm u + vectorNorm w) ^ 2 := by
    rw [vn_sq]
    have hc := re_dot_le u w
    have hc' := re_dot_le w u
    have hu := vn_sq u
    have hw := vn_sq w
    simp only [star_add, add_dotProduct, dotProduct_add, Complex.add_re]
    nlinarith
  nlinarith [vn_nonneg (u + w), vn_nonneg u, vn_nonneg w]

lemma vn_smul (c : ℂ) (v : N → ℂ) : vectorNorm (c • v) = ‖c‖ * vectorNorm v := by
  unfold vectorNorm
  rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.sq_norm]

lemma vn_neg (v : N → ℂ) : vectorNorm (-v) = vectorNorm v := by
  rw [show -v = (-1 : ℂ) • v by simp, vn_smul]; simp

lemma vn_sub_le (u w : N → ℂ) : vectorNorm (u - w) ≤ vectorNorm u + vectorNorm w := by
  rw [sub_eq_add_neg]
  calc vectorNorm (u + -w) ≤ vectorNorm u + vectorNorm (-w) := vn_add_le _ _
    _ = vectorNorm u + vectorNorm w := by rw [vn_neg]

variable [DecidableEq N]

lemma vn_unitary (U : Matrix N N ℂ) (hU : Uᴴ * U = 1) (v : N → ℂ) :
    vectorNorm (U *ᵥ v) = vectorNorm v := by
  have h : vectorNorm (U *ᵥ v) ^ 2 = vectorNorm v ^ 2 := by
    rw [vn_sq, vn_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have := abs_eq_abs.mpr (Or.inl rfl : vectorNorm v = vectorNorm v ∨ _)
  nlinarith [vn_nonneg (U *ᵥ v), vn_nonneg v, sq_nonneg (vectorNorm (U *ᵥ v) - vectorNorm v),
    sq_nonneg (vectorNorm (U *ᵥ v) + vectorNorm v)]

end norms

lemma pair_alg {R : Type*} [Ring R] (a b c : R) (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) :
    (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) - (a + a) - (a + a) + (b * c + c * b) +
        (b * c + c * b) := by
  have key : (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + a * a + b * b + c * c) + (1 + a * a + b * b + c * c) - (a + a) - (a + a) +
        (b * c + c * b) + (b * c + c * b) := by noncomm_ring
  rw [key, ha, hb, hc]

/-! ### Lifting to the joint space -/

section lift

/-- `X ↦ X ⊗ 1`. -/
noncomputable def Lf (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  X ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)

/-- `Y ↦ 1 ⊗ Y`. -/
noncomputable def Rf (Y : Matrix (Fin e) (Fin e) ℂ) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Y

lemma Lf_add (X Y : Matrix (Fin d) (Fin d) ℂ) : (Lf (X + Y) : Matrix (Fin d × Fin e) _ ℂ) =
    Lf X + Lf Y := by simp [Lf, Matrix.add_kronecker]

lemma Lf_mul (X Y : Matrix (Fin d) (Fin d) ℂ) : (Lf (X * Y) : Matrix (Fin d × Fin e) _ ℂ) =
    Lf X * Lf Y := by simp [Lf, ← Matrix.mul_kronecker_mul]

lemma Lf_one : (Lf (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin e) _ ℂ) = 1 := by
  simp [Lf, Matrix.one_kronecker_one]

lemma Lf_neg (X : Matrix (Fin d) (Fin d) ℂ) : (Lf (-X) : Matrix (Fin d × Fin e) _ ℂ) = -Lf X := by
  ext i j; simp [Lf, kroneckerMap_apply]

lemma Lf_sub (X Y : Matrix (Fin d) (Fin d) ℂ) : (Lf (X - Y) : Matrix (Fin d × Fin e) _ ℂ) =
    Lf X - Lf Y := by rw [sub_eq_add_neg, Lf_add, Lf_neg, ← sub_eq_add_neg]

lemma Lf_smul (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (Lf (c • X) : Matrix (Fin d × Fin e) _ ℂ) = c • Lf X := by
  simp [Lf, Matrix.smul_kronecker]

lemma Rf_add (X Y : Matrix (Fin e) (Fin e) ℂ) : (Rf (X + Y) : Matrix (Fin d × Fin e) _ ℂ) =
    Rf X + Rf Y := by simp [Rf, Matrix.kronecker_add]

lemma Rf_mul (X Y : Matrix (Fin e) (Fin e) ℂ) : (Rf (X * Y) : Matrix (Fin d × Fin e) _ ℂ) =
    Rf X * Rf Y := by simp [Rf, ← Matrix.mul_kronecker_mul]

lemma Rf_one : (Rf (1 : Matrix (Fin e) (Fin e) ℂ) : Matrix (Fin d × Fin e) _ ℂ) = 1 := by
  simp [Rf, Matrix.one_kronecker_one]

lemma LR_comm (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin e) (Fin e) ℂ) :
    (Lf X : Matrix (Fin d × Fin e) _ ℂ) * Rf Y = Rf Y * Lf X := by
  simp only [Lf, Rf, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma Lf_unitary (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ * X = 1) :
    (Lf X : Matrix (Fin d × Fin e) _ ℂ)ᴴ * Lf X = 1 := by
  simp [Lf, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hX,
    Matrix.one_kronecker_one]

lemma Rf_unitary (Y : Matrix (Fin e) (Fin e) ℂ) (hY : Yᴴ * Y = 1) :
    (Rf Y : Matrix (Fin d × Fin e) _ ℂ)ᴴ * Rf Y = 1 := by
  simp [Rf, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hY,
    Matrix.one_kronecker_one]

end lift

/-! ### The abstract estimate -/

section chain

variable {N : Type} [Fintype N] [DecidableEq N]

lemma vn_mul_le (X : Matrix N N ℂ) (c : ℝ) (hX : ∀ w, vectorNorm (X *ᵥ w) ≤ c * vectorNorm w)
    (Y : Matrix N N ℂ) (v : N → ℂ) : vectorNorm ((X * Y) *ᵥ v) ≤ c * vectorNorm (Y *ᵥ v) := by
  rw [← mulVec_mulVec]; exact hX _

lemma un_bound (U : Matrix N N ℂ) (hU : Uᴴ * U = 1) (w : N → ℂ) :
    vectorNorm (U *ᵥ w) ≤ 1 * vectorNorm w := by rw [vn_unitary U hU, one_mul]

lemma un_mul (U V : Matrix N N ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, show Vᴴ * Uᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V by simp only [Matrix.mul_assoc],
    hU, Matrix.mul_one, hV]

/-- The chain of estimates for one ordering `(a, b, c)` of the three observables. -/
lemma chain (Aa Ab Ac Rb Rc : Matrix N N ℂ) (ψ : N → ℂ)
    (hAa : Aaᴴ * Aa = 1) (hAb : Abᴴ * Ab = 1) (hAc : Acᴴ * Ac = 1)
    (hAb2 : Ab * Ab = 1) (hAc2 : Ac * Ac = 1)
    (hRbA : ∀ X : Matrix N N ℂ, (X = Aa ∨ X = Ab ∨ X = Ac) → Rb * X = X * Rb)
    (hRcA : ∀ X : Matrix N N ℂ, (X = Aa ∨ X = Ab ∨ X = Ac) → Rc * X = X * Rc)
    (hRbn : ∀ w, vectorNorm (Rb *ᵥ w) ≤ 3 * vectorNorm w)
    (hRcn : ∀ w, vectorNorm (Rc *ᵥ w) ≤ 3 * vectorNorm w)
    (pa pc qb qc : ℝ)
    (hPa : vectorNorm ((Ab * Ac + Ac * Ab - (2 : ℂ) • Aa) *ᵥ ψ) ≤ pa)
    (hPc : vectorNorm ((Aa * Ab + Ab * Aa - (2 : ℂ) • Ac) *ᵥ ψ) ≤ pc)
    (hQb : vectorNorm ((Ab - Rb) *ᵥ ψ) ≤ qb)
    (hQc : vectorNorm ((Ac - Rc) *ᵥ ψ) ≤ qc) :
    vectorNorm ((Aa * Ab * Ac - 1) *ᵥ ψ) ≤ 2 * qc + 3 * ((pc + (4 * pa + 4 * qb) / 2) / 2) := by
  set Pa := Ab * Ac + Ac * Ab - (2 : ℂ) • Aa with hPadef
  set Pc := Aa * Ab + Ab * Aa - (2 : ℂ) • Ac with hPcdef
  set C := Aa * Ab - Ab * Aa with hCdef
  set M := Aa * Ab - Ac with hMdef
  -- norms of the polynomials
  have nPa : ∀ w, vectorNorm (Pa *ᵥ w) ≤ 4 * vectorNorm w := by
    intro w
    have h1 := vn_unitary (Ab * Ac) (un_mul _ _ hAb hAc) w
    have h2 := vn_unitary (Ac * Ab) (un_mul _ _ hAc hAb) w
    have h3 := vn_unitary Aa hAa w
    calc vectorNorm (Pa *ᵥ w) = vectorNorm ((Ab * Ac) *ᵥ w + (Ac * Ab) *ᵥ w - (2 : ℂ) • (Aa *ᵥ w)) := by
          rw [hPadef, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      _ ≤ vectorNorm ((Ab * Ac) *ᵥ w + (Ac * Ab) *ᵥ w) + vectorNorm ((2 : ℂ) • (Aa *ᵥ w)) :=
          vn_sub_le _ _
      _ ≤ (vectorNorm ((Ab * Ac) *ᵥ w) + vectorNorm ((Ac * Ab) *ᵥ w)) +
            ‖(2 : ℂ)‖ * vectorNorm (Aa *ᵥ w) := by
          gcongr
          · exact vn_add_le _ _
          · rw [vn_smul]
      _ = 4 * vectorNorm w := by rw [h1, h2, h3]; norm_num; ring
  have nM : ∀ w, vectorNorm (M *ᵥ w) ≤ 2 * vectorNorm w := by
    intro w
    have h1 := vn_unitary (Aa * Ab) (un_mul _ _ hAa hAb) w
    have h2 := vn_unitary Ac hAc w
    calc vectorNorm (M *ᵥ w) = vectorNorm ((Aa * Ab) *ᵥ w - Ac *ᵥ w) := by
          rw [hMdef, Matrix.sub_mulVec]
      _ ≤ vectorNorm ((Aa * Ab) *ᵥ w) + vectorNorm (Ac *ᵥ w) := vn_sub_le _ _
      _ = 2 * vectorNorm w := by rw [h1, h2]; ring
  -- commutation of the Bob operators with the polynomials
  have cb1 : Commute Rb Aa := hRbA Aa (Or.inl rfl)
  have cb2 : Commute Rb Ab := hRbA Ab (Or.inr (Or.inl rfl))
  have cb3 : Commute Rb Ac := hRbA Ac (Or.inr (Or.inr rfl))
  have cc1 : Commute Rc Aa := hRcA Aa (Or.inl rfl)
  have cc2 : Commute Rc Ab := hRcA Ab (Or.inr (Or.inl rfl))
  have cc3 : Commute Rc Ac := hRcA Ac (Or.inr (Or.inr rfl))
  have hRbPa : Commute Rb Pa := by
    rw [hPadef]
    exact ((cb2.mul_right cb3).add_right (cb3.mul_right cb2)).sub_right (cb1.smul_right _)
  have hRcM : Commute Rc M := by
    rw [hMdef]
    exact (cc1.mul_right cc2).sub_right cc3
  -- algebraic identities
  have two : ∀ X : Matrix N N ℂ, (2 : ℂ) • X = X + X := fun X => two_smul ℂ X
  have hPAb : Pa * (Ab - Rb) + Rb * Pa = Pa * Ab := by
    rw [hRbPa.eq, Matrix.mul_sub Pa Ab Rb, sub_add_cancel]
  have i1 : (2 : ℂ) • C = Ab * Pa - (Pa * (Ab - Rb) + Rb * Pa) := by
    rw [hPAb]
    clear_value Pa C M Pc
    subst hPadef hCdef
    rw [two, two]
    have key : Ab * (Ab * Ac + Ac * Ab - (Aa + Aa)) - (Ab * Ac + Ac * Ab - (Aa + Aa)) * Ab =
        (Ab * Ab) * Ac - Ac * (Ab * Ab) + ((Aa * Ab - Ab * Aa) + (Aa * Ab - Ab * Aa)) := by
      noncomm_ring
    rw [key, hAb2, Matrix.one_mul, Matrix.mul_one, sub_self, zero_add]
  have i2 : (2 : ℂ) • M = Pc + C := by
    rw [hMdef, hPcdef, hCdef, two, two]; abel
  have i3 : Aa * Ab * Ac - 1 = M * (Ac - Rc) + Rc * M := by
    rw [hRcM.eq, Matrix.mul_sub, sub_add_cancel, hMdef, Matrix.sub_mul, Matrix.mul_assoc Aa Ab Ac,
      hAc2]
  -- the estimates
  have hC : vectorNorm (C *ᵥ ψ) ≤ (4 * pa + 4 * qb) / 2 := by
    have h := congrArg (fun X : Matrix N N ℂ => X *ᵥ ψ) i1
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec] at h
    have hn : vectorNorm (C *ᵥ ψ) = vectorNorm ((2 : ℂ) • (C *ᵥ ψ)) / 2 := by
      rw [vn_smul]; norm_num
    rw [hn, h]
    have t1 : vectorNorm ((Ab * Pa) *ᵥ ψ) ≤ pa := by
      rw [← mulVec_mulVec, vn_unitary Ab hAb]; exact hPa
    have t2 : vectorNorm ((Pa * (Ab - Rb)) *ᵥ ψ) ≤ 4 * qb := by
      rw [← mulVec_mulVec]; exact (nPa _).trans (by gcongr)
    have t3 : vectorNorm ((Rb * Pa) *ᵥ ψ) ≤ 3 * pa := by
      rw [← mulVec_mulVec]; exact (hRbn _).trans (by gcongr)
    have := vn_sub_le ((Ab * Pa) *ᵥ ψ) ((Pa * (Ab - Rb)) *ᵥ ψ + (Rb * Pa) *ᵥ ψ)
    have := vn_add_le ((Pa * (Ab - Rb)) *ᵥ ψ) ((Rb * Pa) *ᵥ ψ)
    have hpa0 : 0 ≤ pa := (vn_nonneg _).trans hPa
    linarith
  have hM : vectorNorm (M *ᵥ ψ) ≤ (pc + (4 * pa + 4 * qb) / 2) / 2 := by
    have h := congrArg (fun X : Matrix N N ℂ => X *ᵥ ψ) i2
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec] at h
    have hn : vectorNorm (M *ᵥ ψ) = vectorNorm ((2 : ℂ) • (M *ᵥ ψ)) / 2 := by
      rw [vn_smul]; norm_num
    rw [hn, h]
    have := vn_add_le (Pc *ᵥ ψ) (C *ᵥ ψ)
    linarith
  rw [i3, Matrix.add_mulVec]
  have t1 : vectorNorm ((M * (Ac - Rc)) *ᵥ ψ) ≤ 2 * qc := by
    rw [← mulVec_mulVec]; exact (nM _).trans (by gcongr)
  have t2 : vectorNorm ((Rc * M) *ᵥ ψ) ≤ 3 * ((pc + (4 * pa + 4 * qb) / 2) / 2) := by
    rw [← mulVec_mulVec]; exact (hRcn _).trans (by gcongr)
  have := vn_add_le ((M * (Ac - Rc)) *ᵥ ψ) ((Rc * M) *ᵥ ψ)
  linarith

end chain

/-! ### The strategy -/

section strat

variable (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)

noncomputable def AA (x : Fin 4) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  Lf (observable (S.alice x))

noncomputable def BB (y : Fin 4) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  Rf (observable (S.bob y))

noncomputable def TT (y : Fin 4) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ := Lf (Tm S y)

noncomputable def VV (y : Fin 4) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  (2 : ℂ) • BB S y - TT S y

noncomputable def RR (x : Fin 4) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  1 + BB S x - BB S 0

variable (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
  (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1)

include hA in
lemma obsA_sq (x : Fin 4) : observable (S.alice x) * observable (S.alice x) = 1 := by
  have h := hA x
  rwa [show star (observable (S.alice x)) = observable (S.alice x) from (obs_herm _).eq] at h

include hB in
lemma obsB_sq (y : Fin 4) : observable (S.bob y) * observable (S.bob y) = 1 := by
  have h := hB y
  rwa [show star (observable (S.bob y)) = observable (S.bob y) from (obs_herm _).eq] at h

include hA in
lemma AA_un (x : Fin 4) : (AA S x)ᴴ * AA S x = 1 := Lf_unitary _ (hA x)

include hB in
lemma BB_un (y : Fin 4) : (BB S y)ᴴ * BB S y = 1 := Rf_unitary _ (hB y)

include hA in
lemma AA_sq (x : Fin 4) : AA S x * AA S x = 1 := by
  rw [AA, ← Lf_mul, obsA_sq S hA, Lf_one]

include hB in
lemma BB_sq (y : Fin 4) : BB S y * BB S y = 1 := by
  rw [BB, ← Rf_mul, obsB_sq S hB, Rf_one]

lemma AB_comm (x y : Fin 4) : Commute (AA S x) (BB S y) := LR_comm _ _

lemma TB_comm (y : Fin 4) : Commute (TT S y) (BB S y) := LR_comm _ _

lemma RA_comm (x z : Fin 4) : Commute (RR S x) (AA S z) := by
  unfold RR
  exact ((Commute.one_left _).add_left (AB_comm S z x).symm).sub_left (AB_comm S z 0).symm

include hB in
lemma RR_norm (x : Fin 4) (w : Fin d × Fin e → ℂ) :
    vectorNorm (RR S x *ᵥ w) ≤ 3 * vectorNorm w := by
  unfold RR
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have h1 := vn_unitary (BB S x) (BB_un S hB x) w
  have h2 := vn_unitary (BB S 0) (BB_un S hB 0) w
  calc vectorNorm (w + BB S x *ᵥ w - BB S 0 *ᵥ w) ≤ vectorNorm (w + BB S x *ᵥ w) +
        vectorNorm (BB S 0 *ᵥ w) := vn_sub_le _ _
    _ ≤ (vectorNorm w + vectorNorm (BB S x *ᵥ w)) + vectorNorm (BB S 0 *ᵥ w) := by
        gcongr; exact vn_add_le _ _
    _ = 3 * vectorNorm w := by rw [h1, h2]; ring

lemma TT0 : TT S 0 = 1 - AA S 1 - AA S 2 - AA S 3 := by
  rw [TT, Tm0, Lf_sub, Lf_sub, Lf_sub, Lf_one]; rfl

lemma TT1 : TT S 1 = -1 + AA S 1 - AA S 2 - AA S 3 := by
  rw [TT, Tm1, Lf_sub, Lf_sub, Lf_add, Lf_neg, Lf_one]; rfl

lemma TT2 : TT S 2 = -1 - AA S 1 + AA S 2 - AA S 3 := by
  rw [TT, Tm2, Lf_sub, Lf_add, Lf_sub, Lf_neg, Lf_one]; rfl

lemma TT3 : TT S 3 = -1 - AA S 1 - AA S 2 + AA S 3 := by
  rw [TT, Tm3, Lf_add, Lf_sub, Lf_sub, Lf_neg, Lf_one]; rfl

lemma AR_eq (x : Fin 4) (hx : x = 1 ∨ x = 2 ∨ x = 3) :
    AA S x - RR S x = (1 / 2 : ℂ) • (VV S 0 - VV S x) := by
  have key : TT S x - TT S 0 = (2 : ℂ) • AA S x - (2 : ℂ) • 1 := by
    rcases hx with rfl | rfl | rfl
    · rw [TT1, TT0]; module
    · rw [TT2, TT0]; module
    · rw [TT3, TT0]; module
  unfold RR VV
  have : (1 / 2 : ℂ) • ((2 : ℂ) • BB S 0 - TT S 0 - ((2 : ℂ) • BB S x - TT S x)) =
      (1 / 2 : ℂ) • (TT S x - TT S 0) + BB S 0 - BB S x := by module
  rw [this, key]
  module

include hB in
lemma Tsq_eq (y : Fin 4) :
    TT S y * TT S y - (4 : ℂ) • 1 = -((TT S y + (2 : ℂ) • BB S y) * VV S y) := by
  unfold VV
  have hc := (TB_comm S y).eq
  have hb := BB_sq S hB y
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, hc, hb, smul_smul]
  module

lemma pair1 (hA2 : ∀ x, AA S x * AA S x = 1) :
    (2 : ℂ) • (AA S 2 * AA S 3 + AA S 3 * AA S 2 - (2 : ℂ) • AA S 1) =
      (TT S 0 * TT S 0 - (4 : ℂ) • 1) + (TT S 1 * TT S 1 - (4 : ℂ) • 1) := by
  have h := pair_alg (AA S 1) (AA S 2) (AA S 3) (hA2 1) (hA2 2) (hA2 3)
  rw [← TT0, ← TT1] at h
  have e : TT S 0 * TT S 0 - (4 : ℂ) • 1 + (TT S 1 * TT S 1 - (4 : ℂ) • 1) =
      (TT S 0 * TT S 0 + TT S 1 * TT S 1) - (8 : ℂ) • 1 := by module
  rw [e, h]
  module

lemma pair2 (hA2 : ∀ x, AA S x * AA S x = 1) :
    (2 : ℂ) • (AA S 1 * AA S 3 + AA S 3 * AA S 1 - (2 : ℂ) • AA S 2) =
      (TT S 0 * TT S 0 - (4 : ℂ) • 1) + (TT S 2 * TT S 2 - (4 : ℂ) • 1) := by
  have h := pair_alg (AA S 2) (AA S 1) (AA S 3) (hA2 2) (hA2 1) (hA2 3)
  rw [show (1 : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) - AA S 2 - AA S 1 - AA S 3 = TT S 0 by
    rw [TT0]; abel, show -1 + AA S 2 - AA S 1 - AA S 3 = TT S 2 by rw [TT2]; abel] at h
  have e : TT S 0 * TT S 0 - (4 : ℂ) • 1 + (TT S 2 * TT S 2 - (4 : ℂ) • 1) =
      (TT S 0 * TT S 0 + TT S 2 * TT S 2) - (8 : ℂ) • 1 := by module
  rw [e, h]
  module

lemma pair3 (hA2 : ∀ x, AA S x * AA S x = 1) :
    (2 : ℂ) • (AA S 1 * AA S 2 + AA S 2 * AA S 1 - (2 : ℂ) • AA S 3) =
      (TT S 0 * TT S 0 - (4 : ℂ) • 1) + (TT S 3 * TT S 3 - (4 : ℂ) • 1) := by
  have h := pair_alg (AA S 3) (AA S 1) (AA S 2) (hA2 3) (hA2 1) (hA2 2)
  rw [show (1 : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) - AA S 3 - AA S 1 - AA S 2 = TT S 0 by
    rw [TT0]; abel, show -1 + AA S 3 - AA S 1 - AA S 2 = TT S 3 by rw [TT3]; abel] at h
  have e : TT S 0 * TT S 0 - (4 : ℂ) • 1 + (TT S 3 * TT S 3 - (4 : ℂ) • 1) =
      (TT S 0 * TT S 0 + TT S 3 * TT S 3) - (8 : ℂ) • 1 := by module
  rw [e, h]
  module

include hA in
lemma TT_norm (y : Fin 4) (w : Fin d × Fin e → ℂ) : vectorNorm (TT S y *ᵥ w) ≤ 4 * vectorNorm w := by
  have u : ∀ x, vectorNorm (AA S x *ᵥ w) = vectorNorm w := fun x => vn_unitary _ (AA_un S hA x) w
  have t3 : ∀ p q r t : Fin d × Fin e → ℂ, vectorNorm (p + q + r + t) ≤
      vectorNorm p + vectorNorm q + vectorNorm r + vectorNorm t := by
    intro p q r t
    calc vectorNorm (p + q + r + t) ≤ vectorNorm (p + q + r) + vectorNorm t := vn_add_le _ _
      _ ≤ vectorNorm (p + q) + vectorNorm r + vectorNorm t := by gcongr; exact vn_add_le _ _
      _ ≤ vectorNorm p + vectorNorm q + vectorNorm r + vectorNorm t := by
          gcongr; exact vn_add_le _ _
  have hn : ∀ v : Fin d × Fin e → ℂ, vectorNorm (-v) = vectorNorm v := vn_neg
  fin_cases y
  · have e : TT S 0 *ᵥ w = w + -(AA S 1 *ᵥ w) + -(AA S 2 *ᵥ w) + -(AA S 3 *ᵥ w) := by
      rw [TT0]; simp only [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    show vectorNorm (TT S 0 *ᵥ w) ≤ _
    rw [e]; refine (t3 _ _ _ _).trans ?_; rw [hn, hn, hn, u, u, u]; linarith
  · have e : TT S 1 *ᵥ w = -w + AA S 1 *ᵥ w + -(AA S 2 *ᵥ w) + -(AA S 3 *ᵥ w) := by
      rw [TT1]; simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec]; abel
    show vectorNorm (TT S 1 *ᵥ w) ≤ _
    rw [e]; refine (t3 _ _ _ _).trans ?_; rw [hn, hn, hn, u, u, u]; linarith
  · have e : TT S 2 *ᵥ w = -w + -(AA S 1 *ᵥ w) + AA S 2 *ᵥ w + -(AA S 3 *ᵥ w) := by
      rw [TT2]; simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec]; abel
    show vectorNorm (TT S 2 *ᵥ w) ≤ _
    rw [e]; refine (t3 _ _ _ _).trans ?_; rw [hn, hn, hn, u, u, u]; linarith
  · have e : TT S 3 *ᵥ w = -w + -(AA S 1 *ᵥ w) + -(AA S 2 *ᵥ w) + AA S 3 *ᵥ w := by
      rw [TT3]; simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec]; abel
    show vectorNorm (TT S 3 *ᵥ w) ≤ _
    rw [e]; refine (t3 _ _ _ _).trans ?_; rw [hn, hn, hn, u, u, u]; linarith

include hA hB in
lemma Tsq_bound (y : Fin 4) :
    vectorNorm ((TT S y * TT S y - (4 : ℂ) • 1) *ᵥ S.state.vec) ≤
      6 * vectorNorm (VV S y *ᵥ S.state.vec) := by
  rw [Tsq_eq S hB, Matrix.neg_mulVec, vn_neg, ← mulVec_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  set w := VV S y *ᵥ S.state.vec
  calc vectorNorm (TT S y *ᵥ w + (2 : ℂ) • (BB S y *ᵥ w))
      ≤ vectorNorm (TT S y *ᵥ w) + vectorNorm ((2 : ℂ) • (BB S y *ᵥ w)) := vn_add_le _ _
    _ ≤ 4 * vectorNorm w + 2 * vectorNorm w := by
        gcongr
        · exact TT_norm S hA y w
        · rw [vn_smul, vn_unitary _ (BB_un S hB y)]; norm_num
    _ = 6 * vectorNorm w := by ring

include hA hB in
lemma P_bound_of (P : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) (y : Fin 4)
    (hP : (2 : ℂ) • P = (TT S 0 * TT S 0 - (4 : ℂ) • 1) + (TT S y * TT S y - (4 : ℂ) • 1)) :
    vectorNorm (P *ᵥ S.state.vec) ≤ 3 * (vectorNorm (VV S 0 *ᵥ S.state.vec) +
      vectorNorm (VV S y *ᵥ S.state.vec)) := by
  have h := congrArg (fun X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ => X *ᵥ S.state.vec) hP
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec] at h
  have hn : vectorNorm (P *ᵥ S.state.vec) = vectorNorm ((2 : ℂ) • (P *ᵥ S.state.vec)) / 2 := by
    rw [vn_smul]; norm_num
  rw [hn, h]
  have := vn_add_le ((TT S 0 * TT S 0 - (4 : ℂ) • 1) *ᵥ S.state.vec)
    ((TT S y * TT S y - (4 : ℂ) • 1) *ᵥ S.state.vec)
  have h0 := Tsq_bound S hA hB 0
  have h1 := Tsq_bound S hA hB y
  linarith

include hB in
lemma Q_bound (x : Fin 4) (hx : x = 1 ∨ x = 2 ∨ x = 3) :
    vectorNorm ((AA S x - RR S x) *ᵥ S.state.vec) ≤ (vectorNorm (VV S 0 *ᵥ S.state.vec) +
      vectorNorm (VV S x *ᵥ S.state.vec)) / 2 := by
  rw [AR_eq S x hx, Matrix.smul_mulVec, vn_smul, Matrix.sub_mulVec]
  have := vn_sub_le (VV S 0 *ᵥ S.state.vec) (VV S x *ᵥ S.state.vec)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith

lemma pair_gen (hA2 : ∀ x, AA S x * AA S x = 1) (x y z : Fin 4)
    (h : (x, y, z) ∈ ({(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)} :
      Finset (Fin 4 × Fin 4 × Fin 4))) :
    (2 : ℂ) • (AA S y * AA S z + AA S z * AA S y - (2 : ℂ) • AA S x) =
      (TT S 0 * TT S 0 - (4 : ℂ) • 1) + (TT S x * TT S x - (4 : ℂ) • 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact pair1 S hA2
  · rw [add_comm (AA S 3 * AA S 2)]; exact pair1 S hA2
  · exact pair2 S hA2
  · rw [add_comm (AA S 3 * AA S 1)]; exact pair2 S hA2
  · exact pair3 S hA2
  · rw [add_comm (AA S 2 * AA S 1)]; exact pair3 S hA2

/-- The sum-of-squares identity: `Σ_y ‖(2 B_y − T_y)ψ‖² = 96 − 128 ω`. -/
lemma sos_eq (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) :
    ∑ y, vectorNorm (VV S y *ᵥ S.state.vec) ^ 2 = 96 - 128 * strategyValue tiltedCube.game S := by
  have hv := value_T S
  have hterm : ∀ y, vectorNorm (VV S y *ᵥ S.state.vec) ^ 2 =
      4 * ip (Rv S.state (Bo S y)) (Rv S.state (Bo S y)) - 4 * born S.state (Tm S y) (Bo S y) +
        ip (Lv S.state (Tm S y)) (Lv S.state (Tm S y)) := by
    intro y
    have e : VV S y *ᵥ S.state.vec = ((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y) := by
      unfold VV
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
      push_cast
      rfl
    rw [vn_sq, e]
    change ip _ _ = _
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_left, ip_smul_right,
      ip_smul_right, ip_comm (Lv S.state (Tm S y)) (Rv S.state (Bo S y)), cross]
    ring
  simp only [hterm, norm_beta S hB, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_norm_tau S hA]
  rw [hv]
  simp
  ring

end strat

end RPaux

open XORFullTilt.Hardness

open RPaux in
/-- Proposition 4.5, p.23, including every order of the three observables.
    No convention is imposed at 000: neither the value nor the conclusion depends on it. -/
theorem solution {d e : ℕ} (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)
    (ε : NNReal)
    (hnear : strategyValue tiltedCube.game S ≥ quantumValue tiltedCube.game - (ε : ℝ))
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) :
    ∀ σ : Equiv.Perm (Fin 3),
      vectorNorm (((((observable (S.alice (σ 0).succ)) *
        (observable (S.alice (σ 1).succ)) *
        (observable (S.alice (σ 2).succ))) - 1) ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ S.state.vec) ≤
        68 * Real.sqrt (13*(ε : ℝ)) := by
  intro σ
  have hε : (0 : ℝ) ≤ ε := ε.2
  set δ : Fin 4 → ℝ := fun y => vectorNorm (VV S y *ᵥ S.state.vec) with hδ
  have hδ0 : ∀ y, 0 ≤ δ y := fun y => vn_nonneg _
  have hsum : ∑ y, δ y ^ 2 ≤ 128 * ε := by
    have h1 := sos_eq S hA hB
    rw [quantum_cubes.1] at hnear
    simp only [hδ]
    linarith
  set a := (σ 0).succ with ha
  set b := (σ 1).succ with hb
  set c := (σ 2).succ with hc
  -- the triple is a permutation of (1, 2, 3)
  have hperm : (a, b, c) ∈ ({(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)} :
      Finset (Fin 4 × Fin 4 × Fin 4)) ∧
      (c, a, b) ∈ ({(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)} :
      Finset (Fin 4 × Fin 4 × Fin 4)) := by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    rw [ha, hb, hc]
    generalize σ 0 = p at *
    generalize σ 1 = q at *
    generalize σ 2 = r at *
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all <;> decide
  have hsq : δ 0 ^ 2 + δ a ^ 2 + δ b ^ 2 + δ c ^ 2 = ∑ y, δ y ^ 2 := by
    rw [Fin.sum_univ_succ, ← Equiv.sum_comp σ (fun i => δ i.succ ^ 2), Fin.sum_univ_three]
    ring
  have hA2 := AA_sq S hA
  have hmem : ∀ x, x = a ∨ x = b ∨ x = c → x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x hx
    have := hperm.1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rcases hx with rfl | rfl | rfl <;> omega
  -- the vector in question
  have hvec : ((((observable (S.alice a)) * (observable (S.alice b)) *
      (observable (S.alice c))) - 1) ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) =
      AA S a * AA S b * AA S c - 1 := by
    show Lf _ = _
    rw [Lf_sub, Lf_mul, Lf_mul, Lf_one]; rfl
  rw [hvec]
  have hch := chain (AA S a) (AA S b) (AA S c) (RR S b) (RR S c) S.state.vec
    (AA_un S hA a) (AA_un S hA b) (AA_un S hA c) (hA2 b) (hA2 c)
    (fun X hX => by
      rcases hX with rfl | rfl | rfl
      · exact (RA_comm S b a).eq
      · exact (RA_comm S b b).eq
      · exact (RA_comm S b c).eq)
    (fun X hX => by
      rcases hX with rfl | rfl | rfl
      · exact (RA_comm S c a).eq
      · exact (RA_comm S c b).eq
      · exact (RA_comm S c c).eq)
    (RR_norm S hB b) (RR_norm S hB c)
    (3 * (δ 0 + δ a)) (3 * (δ 0 + δ c)) ((δ 0 + δ b) / 2) ((δ 0 + δ c) / 2)
    (P_bound_of S hA hB _ a (pair_gen S hA2 a b c hperm.1))
    (P_bound_of S hA hB _ c (pair_gen S hA2 c a b hperm.2))
    (Q_bound S hB b (hmem b (Or.inr (Or.inl rfl))))
    (Q_bound S hB c (hmem c (Or.inr (Or.inr rfl))))
  refine hch.trans ?_
  clear_value δ
  -- Cauchy–Schwarz on four terms
  have hlin : 2 * ((δ 0 + δ c) / 2) + 3 * ((3 * (δ 0 + δ c) + (4 * (3 * (δ 0 + δ a)) +
      4 * ((δ 0 + δ b) / 2)) / 2) / 2) = 16 * δ 0 + 9 * δ a + 3 / 2 * δ b + 11 / 2 * δ c := by ring
  rw [hlin]
  have hL0 : 0 ≤ 16 * δ 0 + 9 * δ a + 3 / 2 * δ b + 11 / 2 * δ c := by
    linarith [hδ0 0, hδ0 a, hδ0 b, hδ0 c]
  have hcs : (16 * δ 0 + 9 * δ a + 3 / 2 * δ b + 11 / 2 * δ c) ^ 2 ≤
      (739 / 2) * (δ 0 ^ 2 + δ a ^ 2 + δ b ^ 2 + δ c ^ 2) := by
    nlinarith [sq_nonneg (16 * δ a - 9 * δ 0), sq_nonneg (16 * δ b - 3 / 2 * δ 0),
      sq_nonneg (16 * δ c - 11 / 2 * δ 0), sq_nonneg (9 * δ b - 3 / 2 * δ a),
      sq_nonneg (9 * δ c - 11 / 2 * δ a), sq_nonneg (3 / 2 * δ c - 11 / 2 * δ b)]
  have hR : (68 * Real.sqrt (13 * (ε : ℝ))) ^ 2 = 60112 * ε := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hR0 : 0 ≤ 68 * Real.sqrt (13 * (ε : ℝ)) := by positivity
  rw [hsq] at hcs
  nlinarith [hcs, hsum, hR, hL0, hR0]
