-- Prove2me | solution 1 for GlobalTheory.QPosCompare.IsRatSub.sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:18.617757+00:00
-- url     : https://prove2.me/submissions/22ec9c0d-f850-4c9a-bcdb-a498087fabb8

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_QPosCompare_isRatSub_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.QPosCompare
variable {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : K →+* ℂ} (j : X →ₛₗ[σ] E)
variable {j}
namespace GlobalTheory.QPosCompare
namespace IsRatSub
theorem _root_.solution {W W' : Submodule ℂ E} (h : IsRatSub j W) (h' : IsRatSub j W') : IsRatSub j (W ⊔ W') := by
  rw [← h, ← h', ← Submodule.span_union, ← Set.image_union]
  exact isRatSub_span _
end IsRatSub
end GlobalTheory.QPosCompare
