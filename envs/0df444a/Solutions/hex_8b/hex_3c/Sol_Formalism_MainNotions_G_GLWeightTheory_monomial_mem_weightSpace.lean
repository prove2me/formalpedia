-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.monomial_mem_weightSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:30.070834+00:00
-- url     : https://prove2.me/submissions/9b9e9d45-747b-4d38-a37a-4a13d4edd84e

import Definitions.hex_2d.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Theorems.hex_90.hex_c3.Thm_Formalism_MainNotions_G_GLWeightTheory_diagonal_derivation_monomial
import Theorems.hex_31.hex_62.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_mem_weightSpace_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (LL : Letters ι) (S : Set ι) (m : ι × Fin n →₀ ℕ) (c : K) :
    monomial m c ∈ weightSp (glOps K n LL S) (wtS LL S m) := by
  rw [polynomial_mem_weightSpace_iff]
  intro a
  rw [diagonal_derivation_monomial, smul_monomial, smul_eq_mul]
end Formalism.MainNotions.G.GLWeightTheory
