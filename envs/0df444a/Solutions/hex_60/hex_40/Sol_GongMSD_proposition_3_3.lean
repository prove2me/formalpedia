-- Prove2me | solution 1 for GongMSD.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:19:40.757388+00:00
-- url     : https://prove2.me/submissions/eee70479-3725-4f6a-91e7-4e8c1b0cb41b

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

open GongMSD

namespace GongMSDProp33

variable {s : ℕ}

lemma v_add_self (v : QBits (Fin s)) : v + v = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (v i)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sgn_add (b b' : ZMod 2) : sgn (b + b') = sgn b * sgn b' := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases b' with rfl | rfl <;>
    simp [sgn, h11, ZMod.val_one]

lemma star_sgn (b : ZMod 2) : star (sgn b) = sgn b := by
  simp [sgn, star_pow]

lemma sgn_sum_finset {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ S, f i) = ∏ i ∈ S, sgn (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn]
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, sgn_add, ih]

lemma sum_zmod2 (g : ZMod 2 → ℂ) : ∑ b : ZMod 2, g b = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

lemma char_sum (w : QBits (Fin s)) :
    ∑ a : QBits (Fin s), sgn (∑ i, a i * w i) = if w = 0 then (2 : ℂ) ^ s else 0 := by
  simp_rw [sgn_sum_finset]
  rw [← Fintype.prod_sum (fun (i : Fin s) (b : ZMod 2) => sgn (b * w i))]
  have hi : ∀ i : Fin s, ∑ b : ZMod 2, sgn (b * w i) = if w i = 0 then (2 : ℂ) else 0 := by
    intro i
    rw [sum_zmod2]
    rcases zmod2_cases (w i) with h | h <;> rw [h] <;> simp [sgn, ZMod.val_one]; norm_num
  simp_rw [hi]
  rw [Fintype.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]; rfl

lemma pX_mul (a : QBits (Fin s)) (B : QOp (Fin s)) (x y : QBits (Fin s)) :
    (pauliX a * B) x y = B (x + a) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a)]
  · simp [pauliX, add_assoc, v_add_self]
  · intro z _ hz
    simp only [pauliX, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h; apply hz; rw [h, add_assoc, v_add_self, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_pX (B : QOp (Fin s)) (a : QBits (Fin s)) (x y : QBits (Fin s)) :
    (B * pauliX a) x y = B x (y + a) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)]
  · simp [pauliX]
  · intro z _ hz; simp [pauliX, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma star_pX (a : QBits (Fin s)) : star (pauliX a) = pauliX a := by
  ext x y
  simp only [Matrix.star_apply, pauliX, Matrix.of_apply]
  by_cases h : x = y + a
  · have h' : y = x + a := by rw [h, add_assoc, v_add_self, add_zero]
    rw [if_pos h', if_pos h, star_one]
  · have h' : ¬ y = x + a := by intro h2; apply h; rw [h2, add_assoc, v_add_self, add_zero]
    rw [if_neg h, if_neg h', star_zero]

lemma dot_add4 (a u v x y : QBits (Fin s)) :
    sgn (∑ i, a i * (u + v + x + y) i) =
      sgn (∑ i, a i * u i) * sgn (∑ i, a i * v i) * sgn (∑ i, a i * x i) * sgn (∑ i, a i * y i) := by
  have : (∑ i, a i * (u + v + x + y) i) =
      (∑ i, a i * u i) + (∑ i, a i * v i) + (∑ i, a i * x i) + (∑ i, a i * y i) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [this, sgn_add, sgn_add, sgn_add]

/-- The right-hand side, after the character sum over `a`. -/
lemma rhs_eq (d : QBits (Fin s) → ℂ) (c : ℂ) (hcstar : star c = c) (ρ : QOp (Fin s))
    (x y : QBits (Fin s)) :
    ∑ a : QBits (Fin s),
        (∑ u, star (sgn (∑ i, a i * u i) * (d u * c)) *
            ∑ v, ρ u v * (sgn (∑ i, a i * v i) * (d v * c))) *
          ((sgn (∑ i, a i * x i) * (d x * c)) * star (sgn (∑ i, a i * y i) * (d y * c))) =
      ((2 : ℂ) ^ s * c ^ 4) *
        ∑ a : QBits (Fin s), star (d (x + a)) * ρ (x + a) (y + a) * d (y + a) * d x * star (d y) := by
  set K : QBits (Fin s) → QBits (Fin s) → ℂ := fun u v =>
    c ^ 4 * (star (d u) * ρ u v * d v * d x * star (d y)) with hK
  have step1 : ∀ a : QBits (Fin s),
      (∑ u, star (sgn (∑ i, a i * u i) * (d u * c)) *
            ∑ v, ρ u v * (sgn (∑ i, a i * v i) * (d v * c))) *
          ((sgn (∑ i, a i * x i) * (d x * c)) * star (sgn (∑ i, a i * y i) * (d y * c))) =
        ∑ u, ∑ v, sgn (∑ i, a i * (u + v + x + y) i) * K u v := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [dot_add4, hK]
    simp only [star_mul', star_sgn, hcstar]
    have hy : sgn (∑ i, a i * y i) * sgn (∑ i, a i * y i) = 1 := by
      rw [← sgn_add, CharTwo.add_self_eq_zero]; simp [sgn]
    have hu : sgn (∑ i, a i * u i) * sgn (∑ i, a i * u i) = 1 := by
      rw [← sgn_add, CharTwo.add_self_eq_zero]; simp [sgn]
    linear_combination (0 : ℂ) * hy
  simp_rw [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ u : QBits (Fin s),
      ∑ a : QBits (Fin s), ∑ v, sgn (∑ i, a i * (u + v + x + y) i) * K u v =
        (2 : ℂ) ^ s * K u (u + x + y) := by
    intro u
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, char_sum]
    rw [Finset.sum_eq_single (u + x + y)]
    · rw [if_pos]
      linear_combination v_add_self u + v_add_self x + v_add_self y
    · intro v _ hv
      rw [if_neg, zero_mul]
      intro h; apply hv
      linear_combination h - v_add_self u - v_add_self x - v_add_self y
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step2]
  rw [show (∑ u : QBits (Fin s), (2 : ℂ) ^ s * K u (u + x + y)) =
      ∑ a : QBits (Fin s), (2 : ℂ) ^ s * K (x + a) (x + a + x + y) from
    (Equiv.sum_comp (Equiv.addLeft x) (fun u => (2 : ℂ) ^ s * K u (u + x + y))).symm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hxa : x + a + x + y = y + a := by linear_combination v_add_self x
  rw [hxa, hK]
  ring

end GongMSDProp33

open GongMSDProp33 in
/-- **Proposition 3.3** (twirling; arXiv:2608.09727v1, p. 14, corrected index set). Let `U` be a
diagonal third-level `s`-qubit operator, `M_a = U X^a U†` and `|A_a⟩ = Z^a U |+⟩^{⊗s}` for
`a ∈ F_2^s`. For every density matrix `ρ`,
`2^{-s} Σ_{a ∈ F_2^s} M_a ρ M_a† = Σ_{a ∈ F_2^s} ⟨A_a|ρ|A_a⟩ |A_a⟩⟨A_a|`. -/
theorem solution (s : ℕ) (U : QOp (Fin s)) (hdiag : U.IsDiag)
    (h3 : U ∈ cliffordLevel (Fin s) 3) (ρ : QOp (Fin s)) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let plus : QBits (Fin s) → ℂ := fun _ => ((Real.sqrt (2 ^ s) : ℝ) : ℂ)⁻¹
    let A : QBits (Fin s) → QBits (Fin s) → ℂ := fun a => pauliZ a *ᵥ (U *ᵥ plus)
    let M : QBits (Fin s) → QOp (Fin s) := fun a => U * pauliX a * star U
    ((2 : ℂ) ^ s)⁻¹ • ∑ a, M a * ρ * star (M a) =
      ∑ a, (star (A a) ⬝ᵥ (ρ *ᵥ A a)) • Matrix.vecMulVec (A a) (star (A a)) := by
  intro plus A M
  obtain ⟨d, rfl⟩ : ∃ d : QBits (Fin s) → ℂ, U = Matrix.diagonal d :=
    ⟨_, hdiag.diagonal_diag.symm⟩
  set c : ℂ := ((Real.sqrt (2 ^ s) : ℝ) : ℂ)⁻¹ with hc
  have hcstar : star c = c := by
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hc2 : c ^ 2 = ((2 : ℂ) ^ s)⁻¹ := by
    rw [hc, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hA : ∀ a v, A a v = sgn (∑ i, a i * v i) * (d v * c) := by
    intro a v
    simp only [A, plus, pauliZ, Matrix.mulVec_diagonal]
    rfl
  have hstarD : star (Matrix.diagonal d) = Matrix.diagonal (star d) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hstarD2 : star (Matrix.diagonal (star d)) = Matrix.diagonal d := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_star]
  have hM : ∀ a, M a * ρ * star (M a) =
      (((Matrix.diagonal d * (pauliX a * (Matrix.diagonal (star d) * ρ))) * Matrix.diagonal d) *
        pauliX a) * Matrix.diagonal (star d) := by
    intro a
    simp only [M, star_mul, star_star, star_pX, hstarD, hstarD2, Matrix.mul_assoc]
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [hM, Matrix.mul_diagonal, mul_pX, Matrix.diagonal_mul, pX_mul]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Matrix.mulVec,
    smul_eq_mul]
  simp only [hA]
  rw [rhs_eq d c hcstar ρ x y]
  have h4 : (2 : ℂ) ^ s * c ^ 4 = ((2 : ℂ) ^ s)⁻¹ := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
    field_simp
  rw [h4, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

