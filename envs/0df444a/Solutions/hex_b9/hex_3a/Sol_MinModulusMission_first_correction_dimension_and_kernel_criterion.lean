-- Prove2me | solution 1 for MinModulusMission.first_correction_dimension_and_kernel_criterion
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T17:02:18.317052+00:00
-- url     : https://prove2.me/submissions/e8711f0b-c4b8-4d24-9fec-a4d6a57a6c0c

import Mathlib

/-!
A finite first-correction criterion implies the required dimension comparison
and rules out every coefficient sequence of a block-pencil kernel. The
criterion is an explicit hypothesis. Its validity for a suitable anchor of
every mission tuple is not proved here.
-/

namespace FirstCorrectionCriterion

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The induced map from ker D to coker D is injective. -/
theorem dimension_bound [FiniteDimensional K V] [FiniteDimensional K W]
    (D E : V →ₗ[K] W)
    (h : ∀ v w, D v = 0 → D w = E v → v = 0) :
    Module.finrank K V ≤ Module.finrank K W := by
  let f : LinearMap.ker D →ₗ[K] W ⧸ LinearMap.range D :=
    (LinearMap.range D).mkQ.comp (E.comp (LinearMap.ker D).subtype)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro v hv
    have hezero : (LinearMap.range D).mkQ (E v.val) = 0 := hv
    have he : E v.val ∈ LinearMap.range D := by
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hezero
    obtain ⟨w, hw⟩ := he
    have hz := h v.val w v.property hw
    change v = 0
    exact Subtype.ext hz
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hr := D.finrank_range_add_finrank_ker
  have hq := (LinearMap.range D).finrank_quotient_add_finrank
  omega

/-- A coefficient sequence satisfying the block-pencil equations at infinity
vanishes if the first correction detects every leading null vector. -/
theorem coefficient_sequences_zero
    (A : U →ₗ[K] U) (B : V →ₗ[K] U) (C : U →ₗ[K] W) (D : V →ₗ[K] W)
    (h : ∀ v w, D v = 0 → D w = C (B v) → v = 0)
    (u : ℕ → U) (v : ℕ → V) (hu : u 0 = 0)
    (hfirst : ∀ m, u (m+1) + A (u m) + B (v m) = 0)
    (hsecond : ∀ m, C (u m) + D (v m) = 0) :
    (∀ m, u m = 0) ∧ (∀ m, v m = 0) := by
  have step (m : ℕ) (hm : u m = 0) : v m = 0 ∧ u (m+1) = 0 := by
    have hd : D (v m) = 0 := by simpa [hm] using hsecond m
    have hb : u (m+1) + B (v m) = 0 := by simpa [hm] using hfirst m
    have hc : C (u (m+1)) + C (B (v m)) = 0 := by
      simpa using congrArg C hb
    have he : D (v (m+1)) = C (B (v m)) :=
      add_left_cancel ((hsecond (m+1)).trans hc.symm)
    have hv := h (v m) (v (m+1)) hd he
    exact ⟨hv, by simpa [hv] using hb⟩
  have hall : ∀ m, u m = 0 := by
    intro m
    induction m with
    | zero => exact hu
    | succ m hm => exact (step m hm).2
  exact ⟨hall, fun m => (step m (hall m)).1⟩

/-- Apply the dimension criterion only to the unmatched parts of two finite
sets. This gives the full cardinality comparison without a polynomial rank
argument or a matching assumption. -/
theorem finset_card_bound {ι : Type*} [DecidableEq ι]
    (S T : Finset ι)
    (D E : ((↥(S \ T)) → K) →ₗ[K] ((↥(T \ S)) → K))
    (h : ∀ v w, D v = 0 → D w = E v → v = 0) : S.card ≤ T.card := by
  have he : (S \ T).card ≤ (T \ S).card := by
    simpa using dimension_bound D E h
  have hs := Finset.card_sdiff_add_card_inter S T
  have ht := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at ht
  omega

end FirstCorrectionCriterion


theorem solution (K U V W : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (A : U →ₗ[K] U) (B : V →ₗ[K] U) (C : U →ₗ[K] W) (D : V →ₗ[K] W)
    (h : ∀ v w, D v = 0 → D w = C (B v) → v = 0) :
    Module.finrank K V ≤ Module.finrank K W ∧
    ∀ (u : ℕ → U) (v : ℕ → V), u 0 = 0 →
      (∀ m, u (m+1) + A (u m) + B (v m) = 0) →
      (∀ m, C (u m) + D (v m) = 0) →
      (∀ m, u m = 0) ∧ (∀ m, v m = 0) := by
  refine ⟨FirstCorrectionCriterion.dimension_bound D (C.comp B) h, ?_⟩
  exact FirstCorrectionCriterion.coefficient_sequences_zero A B C D h

#print axioms solution
