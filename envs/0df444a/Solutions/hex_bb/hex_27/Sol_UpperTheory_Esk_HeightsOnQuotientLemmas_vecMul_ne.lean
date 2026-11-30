-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.vecMul_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:48.68257+00:00
-- url     : https://prove2.me/submissions/ad2fdedb-817c-4232-8d95-56f004d62206

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution {s : Fin 2 → F} (hs : s ≠ 0) (γ : GL (Fin 2) F) : s ᵥ* γ.val ≠ 0 := by
  intro h
  apply hs
  have := congrArg (fun t => t ᵥ* (γ⁻¹ : GL (Fin 2) F).val) h
  simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
  rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at this
end UpperTheory.Esk.HeightsOnQuotientLemmas
