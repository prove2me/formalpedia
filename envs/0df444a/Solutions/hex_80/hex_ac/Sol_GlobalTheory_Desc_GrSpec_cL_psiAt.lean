-- Prove2me | solution 1 for GlobalTheory.Desc.GrSpec.cL_psiAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:47.201525+00:00
-- url     : https://prove2.me/submissions/55f3e172-79e1-4099-88aa-ab9998ea3e76

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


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
theorem _root_.solution (y : AtPrime (piece hN) P) : cL F (psiAt hN P y) = valL hN P y :=
  congrArg Subtype.val ((eqR F).apply_symm_apply (valR hN P y))
end GlobalTheory.Desc.GrSpec
