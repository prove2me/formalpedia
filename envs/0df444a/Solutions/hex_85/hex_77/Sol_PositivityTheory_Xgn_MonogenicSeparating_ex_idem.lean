-- Prove2me | solution 1 for PositivityTheory.Xgn.MonogenicSeparating.ex_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:49.216364+00:00
-- url     : https://prove2.me/submissions/8b40ca3f-2061-4fb6-a9c6-5e94e3de238e

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.MonogenicSeparating
theorem _root_.solution {O V ι : Type} [CommRing O] [CommRing V] [IsLocalRing V] [Fintype ι]
    (e : ι → (O →+* V)) (σ : ι) (T : Subalgebra V (ι → V)) (hT : ∀ a, (fun s => e s a) ∈ T) :
    ∃ u ∈ T, (∀ s, (∀ a, ¬ IsUnit (e s a - e σ a)) → u s = 1) ∧
      ∀ s, (∃ a, IsUnit (e s a - e σ a)) → u s = 0 := by
  classical
  have hA0 : ∀ s, ∃ a, (∃ b, IsUnit (e s b - e σ b)) → IsUnit (e s a - e σ a) := by
    intro s
    by_cases h : ∃ b, IsUnit (e s b - e σ b)
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose A hA using hA0
  obtain ⟨K, hK⟩ : ∃ K : Finset ι, ∀ t, t ∈ K ↔ ∀ a, ¬ IsUnit (e t a - e σ a) :=
    ⟨Finset.univ.filter (fun t => ∀ a, ¬ IsUnit (e t a - e σ a)), fun t => by simp⟩
  obtain ⟨y, hyT, hy⟩ : ∃ y : ι → (ι → V), (∀ s, y s ∈ T) ∧
      ∀ s r, y s r = ∏ t ∈ K, (e r (A s) - e t (A s)) :=
    ⟨fun s => ∏ t ∈ K, ((fun r => e r (A s)) - algebraMap V (ι → V) (e t (A s))),
      fun s => prod_mem fun t _ => T.sub_mem (hT (A s)) (T.algebraMap_mem _),
      fun s r => by simp [Finset.prod_apply]⟩
  have hy0 : ∀ s r, r ∈ K → y s r = 0 := by
    intro s r hr
    rw [hy]
    exact Finset.prod_eq_zero hr (sub_self _)
  have hyu : ∀ r, r ∉ K → IsUnit (y r r) := by
    intro r hr
    have hex : ∃ a, IsUnit (e r a - e σ a) := by
      by_contra hcon
      push_neg at hcon
      exact hr ((hK r).mpr hcon)
    have hu := hA r hex
    rw [hy, IsUnit.prod_iff]
    intro t ht
    have htK := (hK t).mp ht (A r)
    have hsum : (e r (A r) - e t (A r)) + (e t (A r) - e σ (A r)) = e r (A r) - e σ (A r) := by
      ring
    rw [← hsum] at hu
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
    · exact h
    · exact absurd h htK
  refine ⟨∏ s ∈ Finset.univ.filter (fun s => s ∉ K), (1 - Ring.inverse (y s s) • y s),
    prod_mem fun s _ => T.sub_mem T.one_mem (T.smul_mem (hyT s) _), ?_, ?_⟩
  · intro r hr
    have hrK : r ∈ K := (hK r).mpr hr
    rw [Finset.prod_apply]
    apply Finset.prod_eq_one
    intro s _
    simp [hy0 s r hrK]
  · intro r hr
    have hrK : r ∉ K := fun h => by
      obtain ⟨a, ha⟩ := hr
      exact (hK r).mp h a ha
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (i := r) (by simp [hrK])
    simp [Ring.inverse_mul_cancel _ (hyu r hrK)]
end PositivityTheory.Xgn.MonogenicSeparating
