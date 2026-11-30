-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.evalT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:17:06.513843+00:00
-- url     : https://prove2.me/submissions/fd295658-7f16-460d-837f-4a05a83c93ff

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (x : O') (r : AdjoinRoot P) :
    evalT j P M hM (x ⊗ₜ r) = algebraMap E _ (j x) * evalRight P M hM r := by
  unfold evalT; rw [Algebra.TensorProduct.lift_tmul]; rfl
end GlobalTheory.CompanionTheory.UnitNorm
