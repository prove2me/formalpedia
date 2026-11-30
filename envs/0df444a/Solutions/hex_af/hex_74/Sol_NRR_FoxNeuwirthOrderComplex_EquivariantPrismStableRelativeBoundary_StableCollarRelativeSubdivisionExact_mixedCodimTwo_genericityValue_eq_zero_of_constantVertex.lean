-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.mixedCodimTwo_genericityValue_eq_zero_of_constantVertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:26.973308+00:00
-- url     : https://prove2.me/submissions/387950f6-8582-4501-a334-78cf2ebda54c

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
import Theorems.hex_09.hex_21.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivisionExact_codimTwoMinor_eq_zero_of_constantVertex

set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
theorem _root_.solution
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (q : C.Cell)
    (f : CodimTwoFace p)
    (hnonpure : ¬ IsPurelyHorizontalCodimTwo hp C q f)
    (c : Fin (p - 1))
    (hconstant : ∀ r : Fin (p - 1),
      vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.lastLabel hp)) :
    genericityValue hp C a (Sum.inr ⟨(q, f), hnonpure⟩) = 0 := by
  exact codimTwoMinor_eq_zero_of_constantVertex hp C a q f c hconstant
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
