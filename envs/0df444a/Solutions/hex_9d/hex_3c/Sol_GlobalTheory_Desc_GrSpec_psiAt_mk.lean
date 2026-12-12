-- Prove2me | solution 1 for GlobalTheory.Desc.GrSpec.psiAt_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:03.032428+00:00
-- url     : https://prove2.me/submissions/03b8db25-6123-4ecc-b36c-d7869276cfd6

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
import Theorems.hex_80.hex_ac.Thm_GlobalTheory_Desc_GrSpec_cL_psiAt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GrSpec
variable {R F : Type} [CommRing R] [Field F] {c₀ : R →+* F} {N : ℕ → Set F}
variable (hN : GradedFam c₀ N) (P : Ideal (ring hN)) [P.IsPrime]
namespace GlobalTheory.Desc.GrSpec
theorem _root_.solution (g : NumDenSameDeg (piece hN) P.primeCompl) :
    psiAt hN P (mk g) = ((g.num : ring hN) : F[X]).coeff g.deg / ((g.den : ring hN) : F[X]).coeff g.deg :=
  cL_injective (by rw [cL_psiAt, valL_mk])
end GlobalTheory.Desc.GrSpec
