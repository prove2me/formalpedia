-- Prove2me | solution 1 for GlobalTheory.teichmuller_distinguished_span_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:35.153621+00:00
-- url     : https://prove2.me/submissions/ca895398-d211-4ef7-ad63-553cf04ae465

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_7e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedRegularSequenceStatement
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
import Theorems.hex_a8.hex_de.Thm_GlobalTheory_teichmuller_pow_not_mem_span
import Theorems.hex_cb.hex_34.Thm_GlobalTheory_teichmuller_distinguished_normal_form_iter
import Theorems.hex_58.hex_05.Thm_GlobalTheory_teichmuller_distinguished_span_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [ValuationRing O] [CharP O l] [PerfectRing O l] (x : O), x ≠ 0 → ¬ IsUnit x → IsAdicComplete (Ideal.span {x}) O → ∀ (e : ℕ) (w E' : WittVector l O), 0 < e → IsUnit w → E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w → (Ideal.span {E'}).IsPrime ∧ ((l : ℕ) : WittVector l O) ∉ Ideal.span {E'} := by
  intro l _ O _ _ _ _ _ x hx hxu hc e w E' he hw hE
  have hnot := teichmuller_pow_not_mem_span l O x e w E' hx hxu he hw hE

  have hform : ∀ a : WittVector l O, a ∉ Ideal.span {E'} → ∃ (y : O) (N : ℕ), y ∣ x ^ N ∧
      ∃ u : WittVector l O, IsUnit u ∧ a - WittVector.teichmuller l y * u ∈ Ideal.span {E'} := by
    intro a ha
    have : ¬ ∀ k : ℕ, ∃ c : WittVector l O,
        a - WittVector.teichmuller l x ^ k * c ∈ Ideal.span {E'} :=
      fun h => ha (teichmuller_distinguished_span_closed l O x e w E' hx he hw hE hc a h)
    push_neg at this
    obtain ⟨k, hk⟩ := this
    rcases teichmuller_distinguished_normal_form_iter l O x e w E' hw hE k a with ⟨a', ha'⟩ | ⟨y, hy, u, hu, hya⟩
    · exfalso
      apply hk (WittVector.teichmuller l x ^ (e * k - k) * a')
      convert ha' using 2
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left k he)]
    · exact ⟨y, e * k, hy, u, hu, hya⟩
  have hI : Ideal.span {E'} ≠ ⊤ := by
    intro h
    exact hnot 0 (by rw [h]; exact Submodule.mem_top)
  refine ⟨(Ideal.isPrime_iff).mpr ⟨hI, ?_⟩, ?_⟩
  · intro a b hab
    by_contra hne
    push_neg at hne
    obtain ⟨y, N, hy, u, hu, hya⟩ := hform a hne.1
    obtain ⟨y', N', hy', u', hu', hyb⟩ := hform b hne.2
    obtain ⟨s, hs⟩ := mul_dvd_mul hy hy'
    have h1 : WittVector.teichmuller l (y * y') * (u * u') ∈ Ideal.span {E'} := by
      have := Ideal.sub_mem _ hab (Ideal.add_mem _ (Ideal.mul_mem_right b _ hya)
        (Ideal.mul_mem_left _ (WittVector.teichmuller l y * u) hyb))
      convert this using 1
      rw [map_mul]; ring
    obtain ⟨v, hv⟩ := (hu.mul hu').exists_right_inv
    have h2 : WittVector.teichmuller l (y * y') ∈ Ideal.span {E'} := by
      have := Ideal.mul_mem_right v _ h1
      rwa [mul_assoc, hv, mul_one] at this
    apply hnot (N + N')
    have := Ideal.mul_mem_right (WittVector.teichmuller l s) _ h2
    rw [← map_mul, ← hs, map_mul, map_pow, map_pow, ← pow_add] at this
    exact this
  · intro hl
    apply hnot e
    have : E' - ((l : ℕ) : WittVector l O) * w ∈ Ideal.span {E'} :=
      Ideal.sub_mem _ (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right _ _ hl)
    convert this using 1
    rw [hE]; ring
end GlobalTheory
