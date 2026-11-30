-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.ratBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:24.584038+00:00
-- url     : https://prove2.me/submissions/3378eb67-9991-456c-b72c-1d771d049be9

import Mathlib
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]
omit [Fintype ι]
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
theorem _root_.solution (b : Basis ι ℤ (𝓞 E)) (i : ι) : ratBasis b i = ((b i : 𝓞 E) : E) := by
  simp [ratBasis]
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
