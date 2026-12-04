-- Prove2me | solution 1 for GroundTheory.ProfCoh.map_eq_of_add_neg_one_pow_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:30:00.60895+00:00
-- url     : https://prove2.me/submissions/a7da6b01-2f70-47b3-8258-32f1f7691a3b

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep D] {N : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution {R Z A : Type*} [Ring R] [AddCommGroup Z]
    [Module R Z] [AddCommGroup A] (t : Z →+ A) (s : ℕ) {a b : Z}
    (h : a + (-1 : R) ^ s • b = 0) : t b = (-(-1 : ℤ) ^ s) • t a := by
  have e : (-1 : R) ^ s • b = ((-1 : ℤ) ^ s) • b := by
    rw [← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl
  rw [e] at h
  rcases neg_one_pow_eq_or ℤ s with e | e <;> rw [e] at h ⊢
  · rw [one_smul] at h
    rw [eq_neg_of_add_eq_zero_right h, map_neg, neg_smul, one_smul]
  · rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [← h, neg_neg, one_smul]
end GroundTheory.ProfCoh
