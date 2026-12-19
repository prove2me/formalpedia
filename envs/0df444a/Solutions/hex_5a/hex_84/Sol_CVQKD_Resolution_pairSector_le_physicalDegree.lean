-- Prove2me | solution 1 for CVQKD.Resolution.pairSector_le_physicalDegree
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:58.403486+00:00
-- url     : https://prove2.me/submissions/65ee2c3d-53e4-4753-af07-74ab87f3d3b6

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

private theorem pairPolynomial_homogeneous (n : ℕ) (i j : Fin 2) :
    (pairPolynomial n i j).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro r _
  exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)

private theorem pairMonomial_support (n k : ℕ) (m : PairMultiplicity)
    (hm : ∑ ij, m ij = k) (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) :
    pairMonomial n m d = 0 := by
  have hpoly : (∏ ij : Fin 2 × Fin 2, pairPolynomial n ij.1 ij.2 ^ m ij).IsHomogeneous
      (∑ ij : Fin 2 × Fin 2, 2 * m ij) :=
    IsHomogeneous.prod _ _ _ (fun ij _ => (pairPolynomial_homogeneous n ij.1 ij.2).pow (m ij))
  rw [← Finset.mul_sum, hm] at hpoly
  simp only [pairMonomial, polynomialVector_apply, hpoly.coeff_eq_zero hd, mul_zero]
end CVQKD.Resolution
end

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n k : ℕ) :
    pairSector n k ≤ occupationDegreeSubspace
      (fun d : Occupation (PhysicalModes n) => d.degree) (2 * k) := by
  apply Submodule.span_le.mpr
  rintro v ⟨m, hm, rfl⟩ d hd
  exact pairMonomial_support n k m hm d hd
