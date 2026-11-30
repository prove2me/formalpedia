-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.cycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:37:23.384791+00:00
-- url     : https://prove2.me/submissions/a1633053-3bef-4701-ab49-0c710a6b3930

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
namespace UpperTheory.V.Fr.PF
theorem _root_.solution {C K : Type} [CommRing C] [CommRing K] [Algebra C K] (I : Ideal C) (N : ℤ → Set K)
    (h0 : ∀ x ∈ N 0, ∃ c, algebraMap C K c = x)
    (hm : ∀ a b, 0 < a → b < 0 → ∀ x ∈ N a, ∀ y ∈ N b,
      x * y ∈ N (a + b) ∧ (a + b = 0 → ∃ c ∈ I, algebraMap C K c = x * y))
    (L : Multiset (ℤ × K)) (hL : ∀ p ∈ L, p.2 ∈ N p.1) (hs : (L.map Prod.fst).sum = 0) :
    ∃ c, algebraMap C K c = (L.map Prod.snd).prod ∧ ((∃ p ∈ L, p.1 ≠ 0) → c ∈ I) := by
  classical
  induction hn : L.card using Nat.strong_induction_on generalizing L with
  | _ m ih =>
  by_cases hz : ∃ p ∈ L, p.1 ≠ 0
  · obtain ⟨u, hu, hu0⟩ := hz
    have hp : ∃ p ∈ L, 0 < p.1 := by
      by_contra h
      push Not at h
      have := Multiset.sum_lt_sum (s := L) (f := Prod.fst) (g := fun _ => (0 : ℤ)) h ⟨u, hu, (h u hu).lt_of_ne hu0⟩
      simp [hs] at this
    have hq : ∃ p ∈ L, p.1 < 0 := by
      by_contra h
      push Not at h
      have := Multiset.sum_lt_sum (s := L) (g := Prod.fst) (f := fun _ => (0 : ℤ)) h
        ⟨u, hu, (h u hu).lt_of_ne hu0.symm⟩
      simp [hs] at this
    obtain ⟨p, hpL, hp⟩ := hp
    obtain ⟨q, hqL, hq⟩ := hq
    obtain ⟨L₁, rfl⟩ := Multiset.exists_cons_of_mem hpL
    have hq1 : q ∈ L₁ := (Multiset.mem_cons.1 hqL).resolve_left fun h => by rw [h] at hq; omega
    obtain ⟨L₂, rfl⟩ := Multiset.exists_cons_of_mem hq1
    obtain ⟨h1, h2⟩ := hm _ _ hp hq _ (hL p hpL) _ (hL q hqL)
    have hL₂ : ∀ s ∈ L₂, s.2 ∈ N s.1 := fun s h => hL s (by simp [h])
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons] at hs hn ⊢
    by_cases h : p.1 + q.1 = 0
    · obtain ⟨c, hc, h3⟩ := h2 h
      obtain ⟨d, h4, -⟩ := ih _ (by omega) L₂ hL₂ (by omega) rfl
      exact ⟨c * d, by rw [map_mul, h3, h4, mul_assoc], fun _ => I.mul_mem_right _ hc⟩
    · obtain ⟨d, h4, h5⟩ := ih (L₂.card + 1) (by omega) ((p.1 + q.1, p.2 * q.2) ::ₘ L₂)
        (fun s hs => by
          rcases Multiset.mem_cons.1 hs with rfl | hs
          exacts [h1, hL₂ s hs]) (by simp only [Multiset.map_cons, Multiset.sum_cons]; omega) (by simp)
      exact ⟨d, by simp [h4, mul_assoc], fun _ => h5 ⟨_, Multiset.mem_cons_self _ _, h⟩⟩
  · have h : (L.map Prod.snd).prod ∈ (algebraMap C K).range := by
      refine Subring.multiset_prod_mem _ _ fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      have h1 : p.1 = 0 := by
        by_contra h1
        exact hz ⟨p, hp, h1⟩
      exact h0 _ (h1 ▸ hL p hp)
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc, fun h => absurd h hz⟩
end UpperTheory.V.Fr.PF
