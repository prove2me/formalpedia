-- Prove2me | solution 1 for AgnosticTNS.Aux.BAG.bag_le_torso
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:32.788362+00:00
-- url     : https://prove2.me/submissions/549c4cda-2083-482d-be28-d7be62acce6b

import Mathlib
import Definitions.hex_4c.hex_9b.Def_AgnosticTNS_Supplement_tcw

namespace AgnosticTNS.Aux.BAGpf
open SimpleGraph AgnosticTNS.Supplement


section tor
variable {α : Type*} [DecidableEq α] (core : α → Prop)

lemma suppress_fst {A B : Finset α × (α → α → ℕ)} (h : SuppressStep core A B) :
    ∃ z ∈ A.1, ¬ core z ∧ B.1 = A.1.erase z := by
  obtain ⟨z, hz, hc, h⟩ := h
  refine ⟨z, hz, hc, ?_⟩
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, _, b, _, _, _, _, rfl⟩ <;> rfl

lemma suppress_terminal : ∀ (k : ℕ) (A : Finset α × (α → α → ℕ)), A.1.card = k →
    ∃ B, Relation.ReflTransGen (SuppressStep core) A B ∧ ¬ ∃ B', SuppressStep core B B' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro A hA
  by_cases h : ∃ B', SuppressStep core A B'
  · obtain ⟨B', hB'⟩ := h
    obtain ⟨z, hz, _, h1⟩ := suppress_fst core hB'
    have hlt : B'.1.card < k := by
      rw [h1, Finset.card_erase_of_mem hz]; have := Finset.card_pos.2 ⟨z, hz⟩; omega
    obtain ⟨B, hB, ht⟩ := IH _ hlt B' rfl
    exact ⟨B, Relation.ReflTransGen.head hB' hB, ht⟩
  · exact ⟨A, Relation.ReflTransGen.refl, h⟩

lemma suppress_keep_core {A B : Finset α × (α → α → ℕ)}
    (h : Relation.ReflTransGen (SuppressStep core) A B) :
    ∀ x ∈ A.1, core x → x ∈ B.1 := by
  induction h with
  | refl => exact fun x hx _ => hx
  | tail _ hstep IH =>
    intro x hx hcx
    obtain ⟨z, _, hcz, h1⟩ := suppress_fst core hstep
    rw [h1]
    exact Finset.mem_erase.2 ⟨fun hxz => hcz (hxz ▸ hcx), IH x hx hcx⟩
end tor

lemma card_bag_le_tor {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tor G D t := by
  classical
  unfold tor
  obtain ⟨B, hB, ht⟩ := suppress_terminal (fun a : Fin n ⊕ Fin D.N => a.isLeft = true) _
    ((D.X t).disjSum (Finset.univ.filter fun u => D.T.Adj t u), torsoMult G D t) rfl
  have hne : {c | ∃ B : Finset (Fin n ⊕ Fin D.N) × (Fin n ⊕ Fin D.N → Fin n ⊕ Fin D.N → ℕ),
      Relation.ReflTransGen (SuppressStep fun a => a.isLeft = true)
        ((D.X t).disjSum (Finset.univ.filter fun u => D.T.Adj t u), torsoMult G D t) B ∧
      (¬ ∃ B', SuppressStep (fun a => a.isLeft = true) B B') ∧ B.1.card = c}.Nonempty :=
    ⟨_, B, hB, ht, rfl⟩
  obtain ⟨B0, hB0, -, hc⟩ := Nat.sInf_mem hne
  rw [← hc]
  have hsub : (D.X t).map Function.Embedding.inl ⊆ B0.1 := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact suppress_keep_core _ hB0 _ (Finset.inl_mem_disjSum.2 hv) rfl
  have := Finset.card_le_card hsub
  rwa [Finset.card_map] at this

lemma card_bag_le_width {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tcWidth G D := by
  refine (card_bag_le_tor G D t).trans ?_
  unfold tcWidth
  exact le_trans (le_max_right _ _) (Finset.le_sup (f := fun t => max (adh G D t) (tor G D t))
    (Finset.mem_univ t))

end AgnosticTNS.Aux.BAGpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.BAGpf in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tor G D t ∧ (D.X t).card ≤ tcWidth G D :=
  ⟨card_bag_le_tor G D t, card_bag_le_width G D t⟩
