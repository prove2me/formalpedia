-- Prove2me | solution 1 for GlobalTheory.PurFree.koszul_of_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:05:16.407058+00:00
-- url     : https://prove2.me/submissions/b60c82ab-8ec1-4cb3-b9f0-84ffbc5be8f5

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Theorems.hex_d2.hex_b0.Thm_GlobalTheory_dvd_of_forall_height_eq_one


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
theorem _root_.solution (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Algebra R A] [FaithfulSMul R A]
    (x y : R) (hm : maximalIdeal R = Ideal.span {x, y}) (hx : x ≠ 0)
    (hP : ∀ P : Ideal A, P.IsPrime → P.comap (algebraMap R A) = maximalIdeal R → 2 ≤ P.height)
    (B C : A) (h : x • B + y • C = 0) : ∃ w : A, B = y • w ∧ C = -(x • w) := by
  have hX : algebraMap R A x ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hx
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have hdvd : algebraMap R A x ∣ C := by
    refine GlobalTheory.dvd_of_forall_height_eq_one hX fun p _ hp1 hXp => ?_
    by_cases hYp : algebraMap R A y ∈ p
    · exfalso
      have hcomap : p.comap (algebraMap R A) = maximalIdeal R := by
        apply le_antisymm
        · exact IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ (Ideal.IsPrime.ne_top inferInstance))
        · rw [hm, Ideal.span_le]
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact hXp
          · exact hYp
      have h2 := hP p inferInstance hcomap
      rw [hp1] at h2
      exact absurd h2 (by decide)
    · exact ⟨algebraMap R A y, hYp, ⟨-B, by linear_combination h⟩⟩
  obtain ⟨w', hw'⟩ := hdvd
  refine ⟨-w', ?_, ?_⟩
  · have h0 : algebraMap R A x * (B + algebraMap R A y * w') = 0 := by
      rw [hw'] at h
      linear_combination h
    have h1 := (mul_eq_zero.mp h0).resolve_left hX
    rw [Algebra.smul_def]
    linear_combination h1
  · rw [Algebra.smul_def, hw']
    ring
end GlobalTheory.PurFree
