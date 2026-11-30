-- Prove2me | solution 1 for GlobalTheory.GroupBplus.henselianLocalRing_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:55:30.444133+00:00
-- url     : https://prove2.me/submissions/17aba811-2145-43a4-9542-f2982abeda26

import Mathlib
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GroupBplus
namespace GlobalTheory.GroupBplus
theorem _root_.solution (S K : Type) [CommRing S] [IsDomain S] [IsLocalRing S] [IsIntegrallyClosed S]
    [Field K] [IsAlgClosed K] [Algebra S K] [IsFractionRing S K] : HenselianLocalRing S where
  is_henselian f hf a₀ h₁ _ := by
    classical
    have hinj : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
    set g := f.map (algebraMap S K) with hgdef
    have hg : g.Monic := hf.map _
    have hint : ∀ α ∈ g.roots, ∃ y : S, algebraMap S K y = α := fun α hα =>
      IsIntegrallyClosed.isIntegral_iff.1 ⟨f, hf, by
        rw [← Polynomial.eval_map]
        exact (Polynomial.mem_roots hg.ne_zero).1 hα⟩
    choose y hy using hint
    set s : Multiset S := g.roots.pmap y fun _ h => h
    have hs : s.map (algebraMap S K) = g.roots := by
      rw [Multiset.map_pmap, Multiset.pmap_congr (q := fun _ => True) (g := fun a _ => a) (H₂ := fun _ _ => trivial) _ (fun a ha _ _ => hy a ha),
        Multiset.pmap_eq_map, Multiset.map_id']
    have hf' : f = (s.map fun a => X - C a).prod := by
      apply Polynomial.map_injective _ hinj
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg IsAlgClosed.card_roots_eq_natDegree
      rw [← hs, Multiset.map_map] at e
      rw [← hgdef, ← e]
      congr 1
      exact Multiset.map_congr rfl fun a _ => by simp
    have hev : f.eval a₀ = (s.map fun a => a₀ - a).prod := by
      conv_lhs => rw [hf']
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp)
    rw [hev] at h₁
    obtain ⟨c, hc, hcm⟩ := ((IsLocalRing.maximalIdeal.isMaximal S).isPrime.multiset_prod_mem_iff_exists_mem _).1 h₁
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
    refine ⟨a, ?_, ?_⟩
    · show f.eval a = 0
      rw [hf', Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, by simp⟩)
    · rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hcm
end GlobalTheory.GroupBplus
