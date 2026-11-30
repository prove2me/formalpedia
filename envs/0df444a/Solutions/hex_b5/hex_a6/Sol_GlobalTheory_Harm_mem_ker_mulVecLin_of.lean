-- Prove2me | solution 1 for GlobalTheory.Harm.mem_ker_mulVecLin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:27:31.559873+00:00
-- url     : https://prove2.me/submissions/55bfc5b9-0d25-484f-baed-967deae6fa9e

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (ε : ι → κ → K) (x : κ → K) :
    x ∈ LinearMap.ker (Matrix.of ε).mulVecLin ↔ ∀ a, ε a ⬝ᵥ x = 0 := by
  rw [LinearMap.mem_ker, funext_iff]; rfl
end GlobalTheory.Harm
