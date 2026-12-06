-- Prove2me | solution 1 for GlobalTheory.TameInertia.exists_generator_mod_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:31.791116+00:00
-- url     : https://prove2.me/submissions/7e468c81-cd01-4fa6-b327-2c894401e972

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowSucc
import Definitions.hex_67.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaPowFixesOfCommutative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertia
theorem solution : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (Q : Ideal B) [Q.IsPrime], Q ≠ ⊥ → (∃ π ∈ Q, π ∉ Q ^ 2 ∧ ∀ x ∈ Q, ∃ c, x - c * π ∈ Q ^ 2) ∧ ∀ a b : B, a * b ∈ Q ^ 2 → a ∉ Q → b ∈ Q ^ 2 := by
  intro B _ _ Q hQ hQ0
  have hQt : Q ≠ ⊤ := Ideal.IsPrime.ne_top hQ
  have hmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ hQ0
  refine ⟨?_, fun a b hab ha => ?_⟩
  · obtain ⟨π, hπ, hπ2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self Q hQ0 hQt 2 le_rfl)
    refine ⟨π, hπ, hπ2, fun x hx => ?_⟩
    have hlt : Q ^ (1 + 1) < Ideal.span {π} ⊔ Q ^ 2 := by
      refine lt_of_le_of_ne le_sup_right fun h => hπ2 ?_
      rw [h]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self π)
    have hle : Ideal.span {π} ⊔ Q ^ 2 ≤ Q ^ 1 := by
      rw [pow_one]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ideal.pow_le_self two_ne_zero)
    have heq := Ideal.eq_prime_pow_of_succ_lt_of_le hQ0 hlt hle
    rw [pow_one] at heq
    rw [← heq] at hx
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨c, by simpa using hw⟩
  · have hrad : (Q ^ 2).radical = Q := by
      rw [Ideal.radical_pow Q two_ne_zero, hQ.radical]
    have hprim : (Q ^ 2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact hmax)
    rcases (Ideal.isPrimary_iff.1 hprim).2 (by rw [mul_comm]; exact hab) with h | h
    · exact h
    · rw [hrad] at h
      exact absurd h ha
