-- Prove2me | solution 1 for GlobalTheory.PurFree.exists_span_fin_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:25.881497+00:00
-- url     : https://prove2.me/submissions/9f7f9a4d-540e-4d9a-b88c-d52531d1c7da

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Theorems.hex_f7.hex_9c.Thm_GlobalTheory_PurFree_span_succAbove_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree
namespace GlobalTheory.PurFree
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (e : Fin n → M) (he : Submodule.span R (Set.range e) = ⊤) (a : Fin n → R)
    (ha : ∑ i, a i • e i = 0) (j : Fin n) (hj : IsUnit (a j)) :
    ∃ e' : Fin (n - 1) → M, Submodule.span R (Set.range e') = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := j.pos; omega⟩
  exact ⟨e ∘ j.succAbove, span_succAbove_eq_top e he a ha j hj⟩
end GlobalTheory.PurFree
