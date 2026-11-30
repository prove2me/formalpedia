-- Prove2me | solution 1 for UpperTheory.exists_approximation_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:38:50.619134+00:00
-- url     : https://prove2.me/submissions/a26142ff-92be-4aef-b744-d0650402f499

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_21.hex_2e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres


section
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical
private theorem UpperTheory.integer_mem_valuationSubring {F : Type} [Field F] [NumberField F] (V : ValuationSubring F) (a : 𝓞 F) :
    (a : F) ∈ V := by
  have h : IsIntegral V (a : F) := (RingOfIntegers.isIntegral_coe a).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2
private theorem UpperTheory.valuationSubring_eq_prime {F : Type} [Field F] [NumberField F] (V : ValuationSubring F) (hV : V ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 F), V = v.valuationSubringAtPrime F ∧
      ∀ a : 𝓞 F, a ∈ v.asIdeal ↔ (a : F) ∈ V.nonunits := by
  let f : 𝓞 F →+* V := (algebraMap (𝓞 F) F).codRestrict V (UpperTheory.integer_mem_valuationSubring V)
  let P : Ideal (𝓞 F) := (maximalIdeal V).comap f
  have hP : ∀ a : 𝓞 F, a ∈ P ↔ (a : F) ∈ V.nonunits := fun a =>
    (V.coe_mem_nonunits_iff (a := f a)).symm
  have hinv : ∀ a : 𝓞 F, a ∉ P → (a : F)⁻¹ ∈ V := fun a ha => by
    rw [hP, ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at ha
    exact ha.2
  have hprime : P.IsPrime := Ideal.comap_isPrime f _
  have hne : P ≠ ⊥ := by
    intro h
    apply hV
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (UpperTheory.integer_mem_valuationSubring V a) (hinv b ?_)
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  refine ⟨⟨P, hprime, hne⟩, ?_, hP⟩
  symm
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hV
  rintro x ⟨a, s, hs, rfl⟩
  have := V.mul_mem _ _ (UpperTheory.integer_mem_valuationSubring V a) (hinv s hs)
  simpa using this
end

set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical
namespace UpperTheory
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ → ∀ s : Set (ValuationSubring F), s.Finite → (∀ V ∈ s, V ≠ ⊤) → ∃ x : F, x ≠ 0 ∧ x ∈ O.nonunits ∧ ∀ V ∈ s, V ≠ O → x ∈ V ∧ x⁻¹ ∈ V := by
  intro F _ _ O hO s hs hT
  obtain ⟨w, hw1, hw2⟩ := UpperTheory.valuationSubring_eq_prime O hO
  choose v hv1 hv2 using fun V : s => UpperTheory.valuationSubring_eq_prime V.1 (hT V.1 V.2)
  haveI : Finite s := hs.to_subtype
  haveI : Fintype s := Fintype.ofFinite s
  have h1 : ∀ V : s, ∃ y : 𝓞 F, V.1 ≠ O → y ∈ (v V).asIdeal ∧ 1 - y ∈ w.asIdeal := by
    intro V
    by_cases hVO : V.1 = O
    · exact ⟨0, fun h => absurd hVO h⟩
    have hne : (v V).asIdeal ≠ w.asIdeal := by
      intro h
      apply hVO
      rw [hv1 V, hw1, HeightOneSpectrum.ext h]
    have hsup := Ideal.IsMaximal.coprime_of_ne (v V).isMaximal w.isMaximal hne
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hsup)
    exact ⟨a, fun _ => ⟨ha, by rw [← hab]; simpa using hb⟩⟩
  choose y hy using h1
  by_cases hex : ∃ V : s, V.1 ≠ O
  · let t : Finset s := Finset.univ.filter fun V => V.1 ≠ O
    have hx : 1 - ∏ V ∈ t, y V ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq, map_prod, map_one]
      symm
      refine Finset.prod_eq_one fun V hV => ?_
      have := (hy V (Finset.mem_filter.1 hV).2).2
      rw [← Ideal.Quotient.eq, map_one] at this
      exact this.symm
    have hn : ∀ V : s, V.1 ≠ O → 1 - ∏ V ∈ t, y V ∉ (v V).asIdeal := by
      intro V hV h
      have h2 : ∏ V ∈ t, y V ∈ (v V).asIdeal :=
        Ideal.prod_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ V, hV⟩) (hy V hV).1
      have h3 := Ideal.add_mem _ h h2
      rw [sub_add_cancel] at h3
      exact (v V).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)
    refine ⟨((1 - ∏ V ∈ t, y V : 𝓞 F) : F), ?_, (hw2 _).1 hx, fun V hV hVO => ⟨UpperTheory.integer_mem_valuationSubring V _, ?_⟩⟩
    · obtain ⟨V, hV⟩ := hex
      intro h
      apply hn V hV
      rw [RingOfIntegers.coe_eq_zero_iff.1 h]
      exact zero_mem _
    · have := hn ⟨V, hV⟩ hVO
      rw [hv2, ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at this
      exact this.2
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    exact ⟨a, fun h => ha0 (RingOfIntegers.coe_eq_zero_iff.1 h), (hw2 a).1 ha,
      fun V hV hVO => absurd ⟨⟨V, hV⟩, hVO⟩ hex⟩
end UpperTheory
