-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.good_pair_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:08:21.174866+00:00
-- url     : https://prove2.me/submissions/be47499c-53a6-43ef-9a51-5ed79d14b7b1

import Theorems.hex_68.hex_c3.Thm_StudentTeacher976_Adaptivity_weighted_good_pair_degree_bound
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
open scoped BigOperators Classical
open StudentTeacher976.Adaptivity
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ U.card)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ S ⊆ U, S.card = k - 1 ∧
      U.card - k + 1 ≤ k * (U.filter fun x => x ∉ S ∧ G S x).card := by
  classical
  have hc : ∀V⊆U,V.card=k → 1≤(V.filter fun x=>G (V.erase x) x).card := by
    intro V hVU hVk
    obtain ⟨x,hx,hG⟩ := hgood V hVU hVk
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hG⟩⟩
  obtain ⟨S,hSU,hScard,hbound⟩ := weighted_good_pair_degree_bound U k hk hku G (fun _=>1) hc
  have hcount : U.card.choose k≤U.card.choose (k-1)*(U.filter fun x=>x∉S ∧ G S x).card := by
    simpa using hbound
  have hidentity : U.card.choose k*k=U.card.choose (k-1)*(U.card-k+1) := by
    have hchoose := Nat.choose_succ_right_eq U.card (k-1)
    rw [show U.card-(k-1)=U.card-k+1 by omega] at hchoose
    simpa [Nat.sub_add_cancel hk] using hchoose
  have hApos : 0<U.card.choose (k-1) := Nat.choose_pos (by omega)
  refine ⟨S,hSU,hScard,?_⟩
  have hm := Nat.mul_le_mul_right k hcount
  rw [hidentity] at hm
  nlinarith
end
