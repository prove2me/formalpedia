-- Prove2me | solution 1 for GlobalTheory.RealTranslCob.single_inr_mem_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:43.442786+00:00
-- url     : https://prove2.me/submissions/81742d1d-1a83-4610-b87f-b6333a559918

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RealTranslCob
namespace GlobalTheory.RealTranslCob
theorem _root_.solution {g : ℕ} (i : Fin g) :
    Pi.single (Sum.inr i) (1 : ℝ) ∈ stdLat g := by
  refine Submodule.subset_span ⟨Sum.inr i, ?_⟩
  simp [Pi.basisFun_apply]
end GlobalTheory.RealTranslCob
