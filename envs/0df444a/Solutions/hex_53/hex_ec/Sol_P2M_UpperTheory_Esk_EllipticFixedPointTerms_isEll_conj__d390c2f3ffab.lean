-- Prove2me | solution 1 for P2M_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj__d390c2f3ffab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:40.555796+00:00
-- url     : https://prove2.me/submissions/c84a22fe-1407-4acf-9b67-7bc91febd3da

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
import Theorems.hex_86.hex_85.Thm_UpperTheory_Esk_EllipticFixedPointTerms_isEll_conj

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
theorem _root_.solution (D : Dat F I Gf) (hD : D.Ax) (hE : E0d) (δ γ : PG F) :
    IsEll (δ * γ * δ⁻¹) ↔ IsEll γ := by
  have h := isEll_conj D hD hE γ.out δ.out
  have e1 : ((γ.out : GL (Fin 2) F) : PG F) = γ := Quotient.out_eq γ
  have e2 : ((δ.out : GL (Fin 2) F) : PG F) = δ := Quotient.out_eq δ
  rwa [e1, e2] at h
end UpperTheory.Esk.EllipticFixedPointTerms
