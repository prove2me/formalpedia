-- Prove2me | solution 1 for GlobalTheory.CodimDual.trace_mem_localization_iff_forall_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:43.345266+00:00
-- url     : https://prove2.me/submissions/40a93d68-b94c-4ad9-b6f6-087cd5bf2467

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_ce.hex_68.Thm_GlobalTheory_CodimDual_trace_mem_localization_iff
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
namespace GlobalTheory.CodimDual
theorem _root_.solution :
    ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → ∀ (p : Ideal A), p.IsPrime → p.height = 1 → ∀ t : A, Irreducible t → p = Ideal.span {t} → (∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → Q.height = 1) → (∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → ∃ (s : B) (e : ℕ), 1 ≤ e ∧ s ∈ Q ∧ (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) ∧ (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ (r : K) * algebraMap F K t = a * s ^ e)) → ∀ z : K, (∀ b : B, ∃ r c : A, r ∉ p ∧ (r : F) * Algebra.trace F K (z * b) = c) ↔ ∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → ∀ (s : B) (e : ℕ), 1 ≤ e → s ∈ Q → (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) → (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ (r : K) * algebraMap F K t = a * s ^ e) → ∃ c r : B, r ∉ Q ∧ (r : K) * s ^ (e - 1) * z = c := by
  intro k F K _ _ _ _ _ _ _ _ _ d u hu A _ hA B hB p hp hp1 t _ hpt _ hdata z
  haveI : IsNoetherianRing A := by
    subst hA
    exact isNoetherianRing_of_ringEquiv _ hu.aevalEquiv.toRingEquiv
  haveI : IsIntegrallyClosed A := by
    subst hA
    exact IsIntegrallyClosed.of_equiv hu.aevalEquiv.toRingEquiv
  haveI : CharZero F := charZero_of_injective_ringHom (algebraMap k F).injective
  have hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A) := fun n hn => by
    simpa using (IsUnit.mk0 (n : k) (Nat.cast_ne_zero.2 hn)).map (algebraMap k A)
  subst hB
  have hover : ∀ Q : Ideal (integralClosure A K), Q.under A = p ↔
      ∀ a : A, ∀ b : integralClosure A K, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p) := by
    intro Q
    constructor
    · rintro rfl a b hb
      have : b = algebraMap A _ a := Subtype.ext hb
      rw [this]; rfl
    · intro h
      ext a
      exact h a (algebraMap A _ a) rfl
  have hrel : ∀ (s a r : integralClosure A K) (e : ℕ), r * algebraMap A _ t = a * s ^ e ↔
      (r : K) * algebraMap F K t = a * s ^ e := fun s a r e => Subtype.ext_iff
  have key := trace_mem_localization_iff A F K hchar p hp1 t hpt (by
    simp only [hover, hrel]; exact hdata) z
  simp only [hover, hrel, ← mul_assoc] at key
  exact key
end GlobalTheory.CodimDual
