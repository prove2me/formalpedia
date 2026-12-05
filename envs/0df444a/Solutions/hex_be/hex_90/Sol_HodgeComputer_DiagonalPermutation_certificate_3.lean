-- Prove2me | solution 3 for HodgeComputer.DiagonalPermutation.certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T14:01:37.482534+00:00
-- url     : https://prove2.me/submissions/d80f67b5-a460-4416-9704-492555214991
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Definitions.hex_68.hex_80.Def_HodgeComputerFormal_Algebra
import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Theorems.hex_d8.hex_f3.Thm_HodgeComputer_Formal_HoldoutCover_hasCertificate_of_normalized
import Theorems.hex_61.hex_ad.Thm_HodgeComputer_DiagonalPermutation_chart_and_target_irreducible
import Theorems.hex_7c.hex_99.Thm_HodgeComputer_DiagonalPermutation_normalDerivative_relPrime
import Theorems.hex_e5.hex_77.Thm_HodgeComputer_NormalChart_directional_eq_source
import Theorems.hex_62.hex_94.Thm_HodgeComputer_NormalChart_residue_eq_divergenceNumerator
import Theorems.hex_8e.hex_b5.Thm_HodgeComputer_DiagonalPermutation_holdout_residue_witness

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation
open MvPolynomial

/-- The numeral `5` as a constant polynomial is homogeneous of degree `0`. -/
private lemma hom_five : (5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
  have h1 : (1 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_one (σ := Fin 6) (R := ℂ)
  rw [show (5 : MvPolynomial (Fin 6) ℂ) = 1 + 1 + 1 + 1 + 1 by norm_num]
  exact ((((h1.add h1).add h1).add h1).add h1)

/-- Every monomial of the instance sextic `F` has degree `6`
    (term-mode proof generated from the definition's expression tree). -/
private lemma hom_F : HodgeComputer.DiagonalPermutation.F.IsHomogeneous 6 :=
  ((((((((((((((((((((((((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 6)).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (0 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 6))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (2 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (1 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 11 : ℂ))))).add ((((((hom_five).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (1 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (5 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 7 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 6))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (4 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add (((((hom_five).mul ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 6) 2))).mul ((MvPolynomial.isHomogeneous_X (σ := Fin 6) (R := ℂ) (3 : Fin 6)))).mul ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 3))).mul ((MvPolynomial.isHomogeneous_C (σ := Fin 6) (R := ℂ) (1 / 13 : ℂ))))).add ((MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 6))).add ((MvPolynomial.isHomogeneous_X_pow (4 : Fin 6) 6))).add ((MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 6))

/-- The source `A = X0^3 X3^3 - X1^3 X4^3` is homogeneous of degree `6`. -/
private lemma hom_A : HodgeComputer.DiagonalPermutation.A.IsHomogeneous 6 := by
  unfold HodgeComputer.DiagonalPermutation.A
  apply MvPolynomial.IsHomogeneous.sub
  · exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)
  · exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)

theorem solution :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.DiagonalPermutation.n)
      HodgeComputer.DiagonalPermutation.F
      HodgeComputer.DiagonalPermutation.A
      HodgeComputer.DiagonalPermutation.d
      HodgeComputer.DiagonalPermutation.q := by
  obtain ⟨S, W, Q, hSrel, hres⟩ :=
    HodgeComputer.DiagonalPermutation.holdout_residue_witness
  -- The child and the instance constants live at `AmbientPoly DiagonalPermutation.n`;
  -- the NormalChart lemmas and the HoldoutCover donor live at `AmbientPoly 5`.
  -- The two are definitionally equal (`n` is a def equal to `5`); the crossings
  -- below are made by `exact`-checked retyping, never by `rw` or instance search.
  have hres5 : NormalChart.residue HodgeComputer.DiagonalPermutation.F
        HodgeComputer.DiagonalPermutation.A S W
      = (HodgeComputer.DiagonalPermutation.F : AmbientPoly 5) *
        (Q : AmbientPoly 5) := hres
  have hFirr : Irreducible HodgeComputer.DiagonalPermutation.F :=
    HodgeComputer.DiagonalPermutation.chart_and_target_irreducible.1
  have hprime : Prime HodgeComputer.DiagonalPermutation.F := hFirr.prime
  have hlegal : IsRelPrime HodgeComputer.DiagonalPermutation.F
      (NormalChart.denominator HodgeComputer.DiagonalPermutation.F S) :=
    IsRelPrime.mul_right
      HodgeComputer.DiagonalPermutation.normalDerivative_relPrime hSrel
  have hnormal : (HodgeTestbed.directional HodgeComputer.DiagonalPermutation.F
        (NormalChart.numerator HodgeComputer.DiagonalPermutation.F
          HodgeComputer.DiagonalPermutation.A S W) : AmbientPoly 5)
      = @HMul.hMul (AmbientPoly 5) (AmbientPoly 5) (AmbientPoly 5) _
        HodgeComputer.DiagonalPermutation.A
        (NormalChart.denominator HodgeComputer.DiagonalPermutation.F S) :=
    HodgeComputer.NormalChart.directional_eq_source
      HodgeComputer.DiagonalPermutation.F HodgeComputer.DiagonalPermutation.A S W
  have hdiv : HodgeTestbed.divergenceNumerator
        (NormalChart.denominator HodgeComputer.DiagonalPermutation.F S)
        (NormalChart.numerator HodgeComputer.DiagonalPermutation.F
          HodgeComputer.DiagonalPermutation.A S W)
      = (HodgeComputer.DiagonalPermutation.F : AmbientPoly 5) *
        (Q : AmbientPoly 5) := by
    have e := HodgeComputer.NormalChart.residue_eq_divergenceNumerator
      HodgeComputer.DiagonalPermutation.F HodgeComputer.DiagonalPermutation.A S W
    rw [e] at hres5
    exact hres5
  have hchart : ¬ HodgeComputer.DiagonalPermutation.F ∣
      MvPolynomial.pderiv 0 HodgeComputer.DiagonalPermutation.F := by
    intro hdiv0
    exact hFirr.not_isUnit
      (HodgeComputer.DiagonalPermutation.normalDerivative_relPrime dvd_rfl hdiv0)
  exact HodgeComputer.Formal.HoldoutCover.hasCertificate_of_normalized
    HodgeComputer.DiagonalPermutation.F HodgeComputer.DiagonalPermutation.A
    (NormalChart.denominator HodgeComputer.DiagonalPermutation.F S)
    (NormalChart.numerator HodgeComputer.DiagonalPermutation.F
      HodgeComputer.DiagonalPermutation.A S W)
    Q hom_F hom_A hprime hlegal hnormal hdiv 0 hchart
