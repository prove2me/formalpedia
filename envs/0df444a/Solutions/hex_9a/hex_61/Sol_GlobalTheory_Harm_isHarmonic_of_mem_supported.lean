-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_of_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:06:12.88868+00:00
-- url     : https://prove2.me/submissions/1e83fbf0-fb6b-489e-a318-720185c26803

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_c5.hex_81.Thm_GlobalTheory_Harm_isHarmonic_of_mem_adjoin
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_Harm_isHarmonic_rowForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution {s : Set (Var T p q κ)}
    (h : ∀ t a b k, xVar t a k ∈ s → yVar t b k ∉ s) {P : Poly R T p q κ}
    (hP : P ∈ supported R s) : IsHarmonic P := by
  classical
  refine isHarmonic_of_mem_adjoin ?_ ?_ hP
  · rintro _ ⟨⟨t, r, k⟩, -, rfl⟩
    rw [← rowForm_single]; exact isHarmonic_rowForm _ _ _
  · rintro t a b _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : u = xVar t a k
    · have : v ≠ yVar t b k := fun e' => h t a b k (e ▸ hu) (e' ▸ hv)
      rw [pderiv_X_of_ne this, mul_zero]
    · rw [pderiv_X_of_ne e, zero_mul]
end GlobalTheory.Harm
