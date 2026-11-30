-- Prove2me | solution 1 for GlobalTheory.exists_pow_eq_of_forall_derivation_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:56.873573+00:00
-- url     : https://prove2.me/submissions/63dfbd08-8351-4593-b358-3f1728593f0c

import Mathlib
import Definitions.hex_2a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootOfDerivationZero
import Theorems.hex_85.hex_d7.Thm_GlobalTheory_minpoly_eq_X_pow_sub_C_of_pow_mem
import Theorems.hex_85.hex_a5.Thm_GlobalTheory_isIntegral_of_pow_mem_subfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial IntermediateField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (f : K) (hf : ∀ D : Derivation ℤ K K, D f = 0) : ∃ h : K, h ^ p = f := by
  have hp : p.Prime := Fact.out
  by_contra hne
  let S : Set (Subfield K) := {M | (∀ y : K, y ^ p ∈ M) ∧ f ∉ M}
  have h0 : (frobenius K p).fieldRange ∈ S := by
    refine ⟨fun y => ⟨y, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    exact hne ⟨y, hy⟩
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    refine ⟨sSup c, ⟨fun z => (le_sSup hy : y ≤ sSup c) ((hcS hy).1 z), ?_⟩,
      fun z hz => le_sSup hz⟩
    rw [Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn]
    rintro ⟨z, hz, hfz⟩
    exact (hcS hz).2 hfz) _ h0
  obtain ⟨hMp, hMf⟩ := hM.prop
  have hrank : ∀ x : K, x ∉ M → Module.finrank M M⟮x⟯ = p := by
    intro x hx
    rw [adjoin.finrank (isIntegral_of_pow_mem_subfield p M hMp x),
      minpoly_eq_X_pow_sub_C_of_pow_mem p M hMp x hx, natDegree_X_pow_sub_C]
  have htop : ∀ x : K, x ∈ M⟮f⟯ := by
    intro x
    by_cases hx : x ∈ M
    · exact (M⟮f⟯).algebraMap_mem ⟨x, hx⟩
    have hle : M ≤ (M⟮x⟯).toSubfield := fun z hz => (M⟮x⟯).algebraMap_mem ⟨z, hz⟩
    have hfx : f ∈ M⟮x⟯ := by
      by_contra hcon
      have h1 : (M⟮x⟯).toSubfield ∈ S := ⟨fun y => hle (hMp y), hcon⟩
      exact hx (hM.le_of_ge h1 hle (mem_adjoin_simple_self M x))
    haveI := adjoin.finiteDimensional (isIntegral_of_pow_mem_subfield p M hMp x)
    have heq : M⟮f⟯ = M⟮x⟯ :=
      eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hfx) (by rw [hrank f hMf, hrank x hx])
    rw [heq]; exact mem_adjoin_simple_self M x
  have hsurj : Function.Surjective (aeval f : M[X] →ₐ[M] K) := by
    intro x
    have h1 : x ∈ (M⟮f⟯).toSubalgebra := htop x
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (isIntegral_of_pow_mem_subfield p M hMp f).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    exact h1
  have hd : ∀ q : M[X], aeval f q = 0 → aeval f ((derivative' : Derivation M M[X] M[X]) q) = 0 := by
    intro q hq
    obtain ⟨r, rfl⟩ := minpoly.dvd M f hq
    have h1 : aeval f (derivative (minpoly M f)) = 0 := by
      rw [minpoly_eq_X_pow_sub_C_of_pow_mem p M hMp f hMf]
      simp [derivative_X_pow]
    simp [derivative'_apply, derivative_mul, h1]
  have h2 := hf ((Derivation.liftOfSurjective hsurj hd).restrictScalars ℤ)
  have h3 := Derivation.liftOfSurjective_apply hsurj hd X
  rw [Derivation.restrictScalars_apply] at h2
  simp only [aeval_X, derivative'_apply, derivative_X, map_one] at h3
  exact one_ne_zero (h3.symm.trans h2)
end GlobalTheory
