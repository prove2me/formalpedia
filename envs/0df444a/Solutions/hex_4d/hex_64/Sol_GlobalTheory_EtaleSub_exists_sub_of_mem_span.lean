-- Prove2me | solution 1 for GlobalTheory.EtaleSub.exists_sub_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:10.886289+00:00
-- url     : https://prove2.me/submissions/a08c4e10-e6a7-4c86-8f0f-844980369229

import Mathlib
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (φ : R →+* R) (Φ : M →+ M)
namespace GlobalTheory.EtaleSub
theorem _root_.solution (hΦ : ∀ r x, Φ (r • x) = φ r • Φ x) (hs : ∀ y, ∃ b, φ b - b = y)
    (U : Submodule R M) (y : M) (hy : y ∈ Submodule.span R (fixIn Φ U)) :
    ∃ z ∈ U, Φ z - z = y := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hy
  choose b hb using fun i => hs (c i)
  refine ⟨∑ i, b i • (g i : M), U.sum_mem fun i _ => U.smul_mem _ (g i).2.1, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hΦ, (g i).2.2, ← sub_smul, hb]
end GlobalTheory.EtaleSub
