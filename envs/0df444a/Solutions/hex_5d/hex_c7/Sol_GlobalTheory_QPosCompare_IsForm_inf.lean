-- Prove2me | solution 1 for GlobalTheory.QPosCompare.IsForm.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:34.108432+00:00
-- url     : https://prove2.me/submissions/e48f5e12-a470-4b01-a2dd-7cf6731648a8

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_QPosCompare_IsRatSub_sup
import Theorems.hex_35.hex_c6.Thm_GlobalTheory_QPosCompare_IsForm_orthogonal
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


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
namespace IsForm
theorem _root_.solution [FiniteDimensional ℂ E] (h : IsForm j) {W W' : Submodule ℂ E} (hW : IsRatSub j W)
    (hW' : IsRatSub j W') : IsRatSub j (W ⊓ W') := by
  have := h.orthogonal ((h.orthogonal hW).sup (h.orthogonal hW'))
  rwa [← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at this
end IsForm
end GlobalTheory.QPosCompare
