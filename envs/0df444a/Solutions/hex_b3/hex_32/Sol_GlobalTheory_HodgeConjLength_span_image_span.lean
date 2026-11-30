-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.span_image_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:38:56.402596+00:00
-- url     : https://prove2.me/submissions/632f30f3-5f8f-4e0d-a470-800adb947719

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HodgeConjLength.coe_torsMap

set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {σ : R →+* R} {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution (i : A →ₛₗ[σ] B) (S : Set A) :
    span R (i '' (span R S : Set A)) = span R (i '' S) := by
  refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.map_smulₛₗ]; exact smul_mem _ _ hx
end GlobalTheory.HodgeConjLength
