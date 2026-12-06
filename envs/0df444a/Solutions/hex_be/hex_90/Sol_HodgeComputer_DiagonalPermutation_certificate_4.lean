-- Prove2me | solution 4 for HodgeComputer.DiagonalPermutation.certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T19:31:48.809763+00:00
-- url     : https://prove2.me/submissions/468a0d6c-52bc-41b9-afc8-83278e55c7eb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Theorems.hex_fd.hex_55.Thm_HodgeComputer_HasCertificate_finite_linear_combination
import Theorems.hex_be.hex_9b.Thm_HodgeComputer_Verify_signed_coordinate_transport
import Theorems.hex_f8.hex_f1.Thm_HodgeComputer_DiagonalPermutation_certificate_monomial_x0x3
import Theorems.hex_78.hex_ad.Thm_HodgeComputer_DiagonalPermutation_F_ne_zero

set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n
open HodgeComputer HodgeComputer.DiagonalPermutation
open MvPolynomial
open scoped BigOperators

/-- The numeral `5` as a constant polynomial is homogeneous of degree `0`. -/
private lemma hom_five : (5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
  have h1 : (1 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_one (σ := Fin 6) (R := ℂ)
  rw [show (5 : MvPolynomial (Fin 6) ℂ) = 1 + 1 + 1 + 1 + 1 by norm_num]
  exact ((((h1.add h1).add h1).add h1).add h1)

private lemma hom_F : HodgeComputer.DiagonalPermutation.F.IsHomogeneous 6 :=
  ((((((((((((((((((((((((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 6)).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 6))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 6))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 6))).add ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 6))).add ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 6))

/-- The permutation `e = (0 1)(3 4)` of the six coordinates. -/
private def ePerm : Fin 6 ≃ Fin 6 :=
  (Equiv.swap (0 : Fin 6) 1) * (Equiv.swap (3 : Fin 6) 4)

private lemma ePerm_zero : ePerm (0 : Fin 6) = 1 := by decide
private lemma ePerm_one : ePerm (1 : Fin 6) = 0 := by decide
private lemma ePerm_two : ePerm (2 : Fin 6) = 2 := by decide
private lemma ePerm_three : ePerm (3 : Fin 6) = 4 := by decide
private lemma ePerm_five : ePerm (5 : Fin 6) = 5 := by decide
private lemma ePerm_four : ePerm (4 : Fin 6) = 3 := by decide

/-- `e` preserves the sextic `F` exactly (coefficient-wise, all 24 monomials). -/
private lemma rename_F : MvPolynomial.rename ePerm HodgeComputer.DiagonalPermutation.F
    = HodgeComputer.DiagonalPermutation.F := by
  unfold HodgeComputer.DiagonalPermutation.F
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.rename_X,
    MvPolynomial.rename_C, ePerm_zero, ePerm_one, ePerm_two, ePerm_three, ePerm_four, ePerm_five]
  ring

/-- `e` sends the first monomial source to the second. -/
private lemma rename_A1 :
    MvPolynomial.rename ePerm
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (3 : ℕ))
    = ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  simp only [map_mul, map_pow, MvPolynomial.rename_X, ePerm_zero, ePerm_three]

/-- The second monomial source has a certificate, transported from the first
along `e` by `Verify.signed_coordinate_transport` with all signs `+1`. -/
private lemma cert_A2 :
    HodgeComputer.HasCertificate (n := HodgeComputer.DiagonalPermutation.n)
      HodgeComputer.DiagonalPermutation.F
      ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ))
      HodgeComputer.DiagonalPermutation.d
      HodgeComputer.DiagonalPermutation.q := by
  obtain ⟨D, N, Q, hV⟩ := HodgeComputer.DiagonalPermutation.certificate_monomial_x0x3
  have hV' := HodgeComputer.Verify.signed_coordinate_transport (n := n) (d := d) (q := q)
    ePerm (fun _ => (1 : ℂ)) (by intro i; simp) hV
  have hT : ∀ P : AmbientPoly n,
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => MvPolynomial.X i) P = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, hp]; simp
  simp only [MvPolynomial.C_1, one_mul] at hV'
  simp only [hT] at hV'
  rw [rename_F, rename_A1] at hV'
  exact ⟨_, _, _, hV'⟩

theorem solution :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.DiagonalPermutation.n)
      HodgeComputer.DiagonalPermutation.F
      HodgeComputer.DiagonalPermutation.A
      HodgeComputer.DiagonalPermutation.d
      HodgeComputer.DiagonalPermutation.q := by
  have hF : F ≠ 0 := HodgeComputer.DiagonalPermutation.F_ne_zero
  have hd : F.IsHomogeneous d := hom_F
  have key := HodgeComputer.HasCertificate.finite_linear_combination (n := n) (d := d)
    (q := q) F hF hd
    (fun i => ![((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (3 : ℕ)),
      ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) ^ (3 : ℕ) *
        (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ))] i)
    (fun i => ![(1 : ℂ), -1] i)
    (fun i => by
      fin_cases i
      · simpa using HodgeComputer.DiagonalPermutation.certificate_monomial_x0x3
      · simpa using cert_A2)
  convert key using 2
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    MvPolynomial.C_1, one_mul, map_neg, neg_mul]
  unfold HodgeComputer.DiagonalPermutation.A
  rw [sub_eq_add_neg]
