-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.exists_generic_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:17.99537+00:00
-- url     : https://prove2.me/submissions/46462b41-ad64-449c-90c9-ca7a8b34bf0a

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Theorems.hex_5a.hex_f8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_exists_generic_assignment_close
import Theorems.hex_d7.hex_d2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_facetRegular_of_generic
import Theorems.hex_02.hex_de.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_local_regular_and_avoidsCodimTwo_of_generic
import Theorems.hex_d8.hex_c3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_retain_localAffineCoordinateNormMargin
import Theorems.hex_96.hex_15.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_avoidsOrigin_of_coordinateNormMargin
import Theorems.hex_71.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_genericityPolynomial_ne_zero
import Theorems.hex_a4.hex_d0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_genericityPolynomial_ne_zero


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    {m : Real} (hm : 0 < m)
    (hmargin : LocalAffineCoordinateNormMargin hp N L
      (homotopyAssignment hp N L H) m) :
    Nonempty (Result hp N L H m) := by
  classical
  have hm2 : 0 < m / 2 := by positivity
  obtain ⟨a, hclose, hgeneric⟩ :=
    exists_generic_assignment_close
      (genericityPolynomial hp N L)
      (EquivariantPrismGenericityPolynomials.genericityPolynomial_ne_zero hp N L)
      (homotopyAssignment hp N L H) hm2
  have hretained :
      LocalAffineCoordinateNormMargin hp N L a (m / 2) := by
    have := retain_localAffineCoordinateNormMargin hp N L a
      (homotopyAssignment hp N L H) hmargin hclose
    convert this using 1 ; ring
  have hregular : ∀ q : PrismCell hp N L,
      AffinePositiveRayBoundary.VertexMap.FacetRegular hp (localVertexMap hp N L a q) :=
    fun q => facetRegular_of_generic hp N L a hgeneric q
  have hcodim : ∀ q : PrismCell hp N L,
      AffinePositiveRayBoundary.VertexMap.AvoidsCodimTwoDeviationZero hp (localVertexMap hp N L a q) :=
    fun q => (local_regular_and_avoidsCodimTwo_of_generic hp N L a hgeneric q).2
  have horigin : ∀ q : PrismCell hp N L,
      AffinePositiveRayBoundary.VertexMap.AvoidsOrigin (localVertexMap hp N L a q) :=
    fun q => avoidsOrigin_of_coordinateNormMargin hp N L a hm2 hretained q
  refine ⟨{
    assignment := a
    closeToHomotopy := hclose
    facetRegular := hregular
    avoidsCodimTwo := hcodim
    retainedMargin := hretained
    avoidsOrigin := horigin
    generalPosition := fun q =>
      ⟨hregular q, hcodim q, horigin q⟩
  }⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
