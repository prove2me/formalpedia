-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flag.tens_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:46.100328+00:00
-- url     : https://prove2.me/submissions/db7dcdde-cc07-49ae-b075-2dbdfa0f3fdb

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flag
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
private theorem div_mem_of_mem_span_singleton {R : Subring Ω} {x y : Ω} (hy : y ≠ 0)
    (h : x ∈ Submodule.span R {y}) : x / y ∈ R := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  have e : r • y = (r : Ω) * y := rfl
  rw [← hr, e, mul_div_assoc, div_self hy, mul_one]
  exact r.2
private theorem zpow_mem_lemma_2 {R : Subring Ω} {x : Ω} (hx : x ∈ R) (hxi : x⁻¹ ∈ R) (n : ℤ) :
    x ^ n ∈ R := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hx n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hxi _
variable {E : Type} [AddCommGroup E] [Module Ω E]
end GlobalTheory.CompanionTheory.Ar.Flag
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flag
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flag
theorem _root_.solution {I : Type} [Fintype I] (Λ : I → Lat ξ Ω) (a : I → ℤ) (p : Cpt ξ) (s : I → Ω)
    (hs : ∀ i, (Λ i).IsGenAt p (s i)) : (Lat.tens Λ a).IsGenAt p (∏ i, s i ^ a i) := by
  have hs0 : ∀ i, s i ≠ 0 := fun i => (hs i).1
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hs0 i), ?_⟩
  show Submodule.span (regAt ξ p) {t | ∃ s' : I → Ω, (∀ i, (Λ i).IsGenAt p (s' i)) ∧ t = ∏ i, s' i ^ a i} = _
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro t ⟨s', hs', rfl⟩
    have hs'0 : ∀ i, s' i ≠ 0 := fun i => (hs' i).1
    have hw : ∀ i, s' i / s i ∈ regAt ξ p := fun i => by
      refine div_mem_of_mem_span_singleton (hs0 i) ?_
      rw [← (hs i).2, (hs' i).2]
      exact Submodule.mem_span_singleton_self _
    have hwi : ∀ i, (s' i / s i)⁻¹ ∈ regAt ξ p := fun i => by
      rw [inv_div]
      refine div_mem_of_mem_span_singleton (hs'0 i) ?_
      rw [← (hs' i).2, (hs i).2]
      exact Submodule.mem_span_singleton_self _
    have hc : ∏ i, (s' i / s i) ^ a i ∈ regAt ξ p :=
      prod_mem fun i _ => zpow_mem_lemma_2 (hw i) (hwi i) (a i)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨_, hc⟩, ?_⟩
    show (∏ i, (s' i / s i) ^ a i) * ∏ i, s i ^ a i = ∏ i, s' i ^ a i
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow, div_mul_cancel₀ _ (hs0 i)]
  · apply Submodule.span_mono
    rw [Set.singleton_subset_iff]
    exact ⟨s, hs, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Flag
