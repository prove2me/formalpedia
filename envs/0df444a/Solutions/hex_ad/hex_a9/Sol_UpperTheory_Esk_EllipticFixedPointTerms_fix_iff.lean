-- Prove2me | solution 1 for UpperTheory.Esk.EllipticFixedPointTerms.fix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:30:50.914368+00:00
-- url     : https://prove2.me/submissions/ab0c41ea-bac3-4e23-ab81-6de95205c76b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell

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
theorem _root_.solution (D : Dat F I Gf) (hD : D.Ax) (hE : E0d) (s : Fin 2 → F) (γ δ : GL (Fin 2) F) :
    Fix s ((δ : PG F) * γ * (δ : PG F)⁻¹) ↔ ∃ c : F, (s ᵥ* δ.val) ᵥ* γ.val = c • (s ᵥ* δ.val) :=
  (hE F I Gf D hD).2.2.2.2.2.2.2.2.2.2 s γ δ
end UpperTheory.Esk.EllipticFixedPointTerms
