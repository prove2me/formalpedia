-- Prove2me | solution 1 for GlobalTheory.ModuLR.jS_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:40:29.564231+00:00
-- url     : https://prove2.me/submissions/17b8fca2-9652-42b6-988a-b01e4da83709

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_50.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ModuLR
open Filter
open scoped RestrictedProduct
variable (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
namespace GlobalTheory.ModuLR
theorem _root_.solution : (jS F S : SPart F S × OPart F S → Af F) =
    RestrictedProduct.inclusion _ _ (cofinite_le_principal_compl F S) ∘ jSP F S := by
  funext p; rfl
end GlobalTheory.ModuLR
