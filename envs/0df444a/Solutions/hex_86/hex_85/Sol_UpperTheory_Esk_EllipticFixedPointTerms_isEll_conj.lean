-- Prove2me | solution 1 for UpperTheory.Esk.EllipticFixedPointTerms.isEll_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:44.519927+00:00
-- url     : https://prove2.me/submissions/485be28a-2d0e-4b25-aafa-8b1fafd682c0

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
import Theorems.hex_ad.hex_a9.Thm_UpperTheory_Esk_EllipticFixedPointTerms_fix_iff
import Theorems.hex_ec.hex_66.Thm_UpperTheory_Esk_EllipticFixedPointTerms_fix_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.EllipticFixedPointTerms
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]
namespace UpperTheory.Esk.EllipticFixedPointTerms
theorem _root_.solution (D : Dat F I Gf) (hD : D.Ax) (hE : E0d) (γ δ : GL (Fin 2) F) :
    IsEll ((δ : PG F) * (γ : PG F) * (δ : PG F)⁻¹) ↔ IsEll (γ : PG F) := by
  simp only [IsEll, fix_iff D hD hE, fix_mk D hD hE]
  constructor
  · intro h t ht hc
    refine h (t ᵥ* (δ⁻¹).val) ?_ ?_
    · intro h0
      apply ht
      have := congrArg (· ᵥ* δ.val) h0
      simpa [Matrix.vecMul_vecMul] using this
    · simpa [Matrix.vecMul_vecMul] using hc
  · intro h s hs hc
    refine h (s ᵥ* δ.val) ?_ hc
    intro h0
    apply hs
    have := congrArg (· ᵥ* (δ⁻¹).val) h0
    simpa [Matrix.vecMul_vecMul] using this
end UpperTheory.Esk.EllipticFixedPointTerms
