-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:09.987029+00:00
-- url     : https://prove2.me/submissions/78c70a92-6953-4d66-b405-850f514bf0d4

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
import Theorems.hex_00.hex_5c.Thm_GlobalTheory_HodgeConjLength_torsLen_diag
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_HodgeConjLength_span_image_span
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
variable [IsDomain R] [IsDiscreteValuationRing R] [Module.Free R A] [Module.Finite R A]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution {p : ℕ} (hσ : ∀ r, σ r = r ^ p) (i : A →ₛₗ[σ] B)
    (hi : ∀ (n : ℕ) (b : Basis (Fin n) R A), LinearIndependent R (fun k => i (b k)) ∧
      span R (Set.range fun k => i (b k)) = ⊤) (P : Submodule R A) :
    finrank R (span R (i '' (P : Set A))) = finrank R P ∧
    Module.length R (torsion R (B ⧸ span R (i '' (P : Set A)))) =
      p • Module.length R (torsion R (A ⧸ P)) ∧ Module.length R (torsion R (A ⧸ P)) ≠ ⊤ := by
  obtain ⟨n, bM, bN, f, a, snf⟩ := P.smithNormalForm (Module.finBasis R A)
  have ha : ∀ k, a k ≠ 0 := fun k hk => bN.ne_zero k (Subtype.ext (by rw [snf, hk]; simp))
  have hP : P = span R (Set.range fun k => a k • bM (f k)) := by
    conv_lhs => rw [← P.range_subtype, LinearMap.range_eq_map, ← bN.span_eq, Submodule.map_span,
      ← Set.range_comp]
    congr 2
    funext k
    exact snf k
  obtain ⟨hli, hsp⟩ := hi _ bM
  let c : Basis _ R B := Basis.mk hli hsp.ge
  have hc : ∀ k, c k = i (bM k) := fun k => Basis.mk_apply _ _ _
  have hP1 : span R (i '' (P : Set A)) = span R (Set.range fun k => a k ^ p • c (f k)) := by
    conv_lhs => rw [hP, span_image_span, ← Set.range_comp]
    congr 2
    funext k
    simp [hc, hσ]
  have ha' : ∀ k, a k ^ p ≠ 0 := fun k => pow_ne_zero _ (ha k)
  rw [torsLen_diag c f _ ha' _ hP1, torsLen_diag bM f a ha P hP]
  refine ⟨?_, ?_, ?_⟩
  · rw [hP1, finrank_span_eq_card, finrank_eq_card_basis bN]
    have h1 : LinearIndependent R (fun k => c (f k)) := c.linearIndependent.comp f f.injective
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg k
    simp only [← mul_smul] at hg
    exact (mul_eq_zero.1 (h1 _ hg k)).resolve_right (ha' k)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero (ha k)) p
  · refine ENat.sum_ne_top.2 fun k _ => ?_
    exact Module.length_ne_top_iff.2
      (isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero (ha k)))
end GlobalTheory.HodgeConjLength
