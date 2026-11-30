-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.exists_diff_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:42.661655+00:00
-- url     : https://prove2.me/submissions/8de96541-5527-4790-aa7b-cf4fb1e4d850

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime] :
    ∃ δ ∈ differentIdeal ℤ (𝓞 E), ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ ∀ x ∈ differentIdeal ℤ (𝓞 E), ∃ z, (r : 𝓞 E) * x = z * δ := by
  classical
  set D := differentIdeal ℤ (𝓞 E) with hD
  have hD0 : D ≠ ⊥ := differentIdeal_ne_bot
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (I := D * Ideal.span {(p : 𝓞 E)}) (J := D)
    Ideal.mul_le_left (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.mul_eq_bot, not_or]
      exact ⟨hD0, by rwa [Ideal.span_singleton_eq_bot]⟩)
  obtain ⟨δ, hδD, hδ0, hsup⟩ : ∃ δ ∈ D, δ ≠ 0 ∧ D * Ideal.span {(p : 𝓞 E)} ⊔ Ideal.span {δ} = D := by
    by_cases ha0 : a = 0
    · obtain ⟨d, hdD, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD0
      refine ⟨d, hdD, hd0, ?_⟩
      rw [ha0, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at ha
      rw [ha]
      exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hdD)
    · refine ⟨a, ?_, ha0, ha⟩
      rw [← ha]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have hdec : ∀ x ∈ D, ∃ y ∈ D, ∃ z, x = (p : 𝓞 E) * y + z * δ := by
    intro x hx
    rw [← hsup, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_mul_span_singleton).mp hu
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    exact ⟨y, hy, z, by ring⟩
  have hfin : Finite (𝓞 E ⧸ Ideal.span {δ}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by rwa [Ne, Ideal.span_singleton_eq_bot])
  set H := D.map (Ideal.Quotient.mk (Ideal.span {δ})) with hH
  have hsurj : Function.Surjective (fun h : H => (p : ℕ) • h) := by
    rintro ⟨h, hh⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hh
    obtain ⟨y, hy, z, rfl⟩ := hdec x hx
    refine ⟨⟨Ideal.Quotient.mk _ y, Ideal.mem_map_of_mem _ hy⟩, ?_⟩
    apply Subtype.ext
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨z, rfl⟩), nsmul_eq_mul]
  have hinj : Function.Injective (fun h : H => (p : ℕ) • h) := Finite.injective_iff_surjective.mpr hsurj
  refine ⟨δ, hδD, (Nat.card H : ℤ), ?_, ?_⟩
  · intro hdvd
    have hdvd' : p ∣ Nat.card H := by exact_mod_cast hdvd
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := H) p hdvd'
    have h1 : (p : ℕ) • g = (p : ℕ) • (0 : H) := by rw [smul_zero, ← hg, addOrderOf_nsmul_eq_zero]
    have h2 := hinj h1
    rw [h2, addOrderOf_zero] at hg
    exact hp.out.ne_one hg.symm
  · intro x hx
    have hm : Ideal.Quotient.mk (Ideal.span {δ}) x ∈ H := Ideal.mem_map_of_mem _ hx
    have h0 : Nat.card H • (⟨_, hm⟩ : H) = 0 := card_nsmul_eq_zero'
    have h0' : Ideal.Quotient.mk (Ideal.span {δ}) ((Nat.card H : ℤ) * x) = 0 := by
      have := congrArg Subtype.val h0
      simpa [nsmul_eq_mul] using this
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0')
    exact ⟨z, hz.symm⟩
end PositivityTheory.HtPt.Famproj
