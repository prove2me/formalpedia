-- Prove2me | solution 1 for PvsNP.late_query_distinct_tag_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:29:39.337454+00:00
-- url     : https://prove2.me/submissions/a6c2d5ea-24c2-4bfe-b485-cb906c6a8afd

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

theorem solution {Index Value : Type}
    [Fintype Index] [DecidableEq Index] [DecidableEq Value]
    (data : Index → Value) (selected : Index) (challenge : Finset Value) :
    ((Finset.univ.image (fun i => (i, data i))) ∪
        (challenge.image (fun v => (selected, v)))).card +
      (if data selected ∈ challenge then 1 else 0) =
        Fintype.card Index + challenge.card := by
  let leftTags := Finset.univ.image (fun i => (i, data i))
  let suffix := challenge.image (fun v => (selected, v))
  have prefixCard : leftTags.card = Fintype.card Index := by
    rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),
      Finset.card_univ]
  have suffixCard : suffix.card = challenge.card := by
    exact Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)
  have intersection (tag : Index × Value) :
      tag ∈ leftTags ∩ suffix ↔ tag = (selected, data selected) ∧ data selected ∈ challenge := by
    constructor
    · intro member
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp member).1
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp member).2
      have itsIndex : i = selected := congrArg Prod.fst (hi.trans heq.symm)
      subst i
      have itsValue : v = data selected := congrArg Prod.snd (heq.trans hi.symm)
      exact ⟨hi.symm, itsValue ▸ hv⟩
    · rintro ⟨rfl, h⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨_, h, rfl⟩⟩
  have interCard : (leftTags ∩ suffix).card = if data selected ∈ challenge then 1 else 0 := by
    split
    · rename_i member
      have eq : leftTags ∩ suffix = {(selected, data selected)} := by
        ext tag
        rw [intersection, Finset.mem_singleton, and_iff_left member]
      simp [eq]
    · rename_i missing
      have eq : leftTags ∩ suffix = ∅ := by
        ext tag
        simp [intersection, missing]
      simp [eq]
  change (leftTags ∪ suffix).card + (if data selected ∈ challenge then 1 else 0) = _
  rw [← interCard, Finset.card_union_add_card_inter, prefixCard, suffixCard]

#print axioms solution
