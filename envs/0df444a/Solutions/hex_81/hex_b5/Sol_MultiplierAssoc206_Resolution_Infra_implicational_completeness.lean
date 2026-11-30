-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.Infra.implicational_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:24.022767+00:00
-- url     : https://prove2.me/submissions/1f6d575e-fb0c-4da0-bbf4-f1b46ba6ae4f

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
open MultiplierAssoc206.Resolution
open Classical
namespace COMPAux
variable {α : Type}
theorem der_nil (Φ : CNF α) : IsDerivation Φ [] := by
  intro k hk; simp at hk
theorem der_snoc_iff (Φ : CNF α) (π : List (Clause α)) (C : Clause α) :
    IsDerivation Φ (π ++ [C]) ↔
      IsDerivation Φ π ∧ (C ∈ Φ ∨ ∃ C₁ ∈ π, ∃ C₂ ∈ π, IsResolvent C₁ C₂ C) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk
      have hk' : k < (π ++ [C]).length := by simp; omega
      rcases h k hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; rwa [List.getElem_append_left hk] at h1
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left hk] at hr
        exact hr
    · have hk' : π.length < (π ++ [C]).length := by simp
      rcases h π.length hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa using h1
      · right
        rw [List.getElem_append_left hi, List.getElem_append_left hj] at hr
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hr
        exact ⟨_, List.getElem_mem hi, _, List.getElem_mem hj, hr⟩
  · rintro ⟨h, h2⟩ k hk
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rcases h k hk with h1 | ⟨i, j, hi, hj, hr⟩
      · left; rwa [List.getElem_append_left hk]
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left hk]
        exact hr
    · subst hk
      rcases h2 with h1 | ⟨C₁, h1, C₂, h2, hr⟩
      · left; simpa using h1
      · right
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
        refine ⟨i, j, hi, hj, ?_⟩
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        simpa using hr
theorem der_append (Φ : CNF α) (π₁ : List (Clause α)) (h₁ : IsDerivation Φ π₁) :
    ∀ π₂, IsDerivation Φ π₂ → IsDerivation Φ (π₁ ++ π₂) := by
  intro π₂
  induction π₂ using List.reverseRecOn with
  | nil => intro _; simpa using h₁
  | append_singleton l C ih =>
    intro h
    rw [der_snoc_iff] at h
    rw [← List.append_assoc, der_snoc_iff]
    refine ⟨ih h.1, ?_⟩
    rcases h.2 with h2 | ⟨C₁, hC₁, C₂, hC₂, hr⟩
    · exact Or.inl h2
    · exact Or.inr ⟨C₁, by simp [hC₁], C₂, by simp [hC₂], hr⟩
theorem der_take (Φ : CNF α) (π : List (Clause α)) (h : IsDerivation Φ π) (n : ℕ) :
    IsDerivation Φ (π.take n) := by
  intro k hk
  have hk2 : k < π.length := by simp at hk; omega
  rcases h k hk2 with h1 | ⟨i, j, hi, hj, hr⟩
  · left; simpa using h1
  · right
    refine ⟨i, j, hi, hj, ?_⟩
    simpa using hr
def Derivable (Φ : CNF α) (C : Clause α) : Prop := ∃ π, IsDerivation Φ π ∧ C ∈ π
theorem derivable_ax (Φ : CNF α) (C : Clause α) (h : C ∈ Φ) : Derivable Φ C := by
  refine ⟨[C], ?_, by simp⟩
  have := (der_snoc_iff Φ [] C).2 ⟨der_nil Φ, Or.inl h⟩
  simpa using this
theorem derivable_res (Φ : CNF α) (C₁ C₂ R : Clause α) (h₁ : Derivable Φ C₁)
    (h₂ : Derivable Φ C₂) (hr : IsResolvent C₁ C₂ R) : Derivable Φ R := by
  obtain ⟨π₁, hπ₁, hm₁⟩ := h₁
  obtain ⟨π₂, hπ₂, hm₂⟩ := h₂
  refine ⟨π₁ ++ π₂ ++ [R], ?_, by simp⟩
  rw [der_snoc_iff]
  exact ⟨der_append Φ π₁ hπ₁ π₂ hπ₂, Or.inr ⟨C₁, by simp [hm₁], C₂, by simp [hm₂], hr⟩⟩
noncomputable def lits (Φ : CNF α) : Finset (Literal α) := cnfVars Φ ×ˢ Finset.univ
theorem dedup_exists (Φ : CNF α) : ∀ π : List (Clause α), IsDerivation Φ π →
    ∃ π', IsDerivation Φ π' ∧ π'.Nodup ∧ (∀ c, c ∈ π' ↔ c ∈ π) := by
  intro π
  induction π using List.reverseRecOn with
  | nil => intro _; exact ⟨[], der_nil Φ, List.nodup_nil, by simp⟩
  | append_singleton l C ih =>
    intro h
    rw [der_snoc_iff] at h
    obtain ⟨π', h1, h2, h3⟩ := ih h.1
    by_cases hC : C ∈ l
    · refine ⟨π', h1, h2, ?_⟩
      intro c; rw [h3]; simp only [List.mem_append, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h | rfl); exact h; exact hC
    · refine ⟨π' ++ [C], ?_, ?_, ?_⟩
      · rw [der_snoc_iff]
        refine ⟨h1, ?_⟩
        rcases h.2 with h4 | ⟨C₁, hC₁, C₂, hC₂, hr⟩
        · exact Or.inl h4
        · exact Or.inr ⟨C₁, (h3 _).2 hC₁, C₂, (h3 _).2 hC₂, hr⟩
      · rw [List.nodup_append]
        refine ⟨h2, List.nodup_singleton _, ?_⟩
        intro a ha b hb; simp at hb; subst hb
        intro hab; subst hab; exact hC ((h3 _).1 ha)
      · intro c; simp [h3]
theorem subset_lits (Φ : CNF α) : ∀ π : List (Clause α), IsDerivation Φ π →
    ∀ c ∈ π, c ⊆ lits Φ := by
  intro π
  induction π using List.reverseRecOn with
  | nil => intro _ c hc; simp at hc
  | append_singleton l C ih =>
    intro h
    rw [der_snoc_iff] at h
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih h.1 c hc
    · rcases h.2 with h4 | ⟨C₁, hC₁, C₂, hC₂, x, -, -, rfl⟩
      · intro l hl
        simp only [lits, Finset.mem_product, Finset.mem_univ, and_true, cnfVars,
          Finset.mem_biUnion, Finset.mem_image]
        exact ⟨c, h4, l, hl, rfl⟩
      · intro l hl
        rcases Finset.mem_union.1 hl with hl | hl
        · exact ih h.1 C₁ hC₁ (Finset.mem_of_mem_erase hl)
        · exact ih h.1 C₂ hC₂ (Finset.mem_of_mem_erase hl)
theorem card_lits (Φ : CNF α) : (lits Φ).card = 2 * numVars Φ := by
  simp [lits, numVars, Finset.card_product, mul_comm]
theorem bounded_of_derivable (Φ : CNF α) (C : Clause α) (h : Derivable Φ C) :
    ∃ π, IsDerivation Φ π ∧ π.getLast? = some C ∧ π.length ≤ 4 ^ numVars Φ := by
  obtain ⟨π, hπ, hm⟩ := h
  obtain ⟨π', h1, h2, h3⟩ := dedup_exists Φ π hπ
  have hm' := (h3 C).2 hm
  obtain ⟨i, hi, hiC⟩ := List.getElem_of_mem hm'
  refine ⟨π'.take (i + 1), der_take Φ π' h1 _, ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_take]
    rw [List.getElem?_take]
    simp [Nat.min_eq_left (show i + 1 ≤ π'.length by omega)]
    rw [List.getElem?_eq_getElem hi, hiC]
  · have hsub : ∀ c ∈ π', c ∈ (lits Φ).powerset := by
      intro c hc; rw [Finset.mem_powerset]; exact subset_lits Φ π' h1 c hc
    have hlen : π'.length ≤ 4 ^ numVars Φ := by
      have : π'.toFinset ⊆ (lits Φ).powerset := by
        intro c hc; exact hsub c (List.mem_toFinset.1 hc)
      have h5 := Finset.card_le_card this
      rw [List.toFinset_card_of_nodup h2, Finset.card_powerset, card_lits, pow_mul] at h5
      simpa using h5
    calc (π'.take (i + 1)).length ≤ π'.length := List.length_take_le' _ _
      _ ≤ _ := hlen
theorem complete_aux (Φ : CNF α) : ∀ (k : ℕ) (C : Clause α),
    (cnfVars Φ \ C.image Prod.fst).card = k → ¬ IsTautology C →
    (∀ a : α → Bool, CNFSat a Φ → ClauseSat a C) → ∃ C' ⊆ C, Derivable Φ C' := by
  intro k
  induction k with
  | zero =>
    intro C hk hC himp
    have hsub : cnfVars Φ ⊆ C.image Prod.fst := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk; exact hk
    let a : α → Bool := fun y => if (y, true) ∈ C then false else true
    have hfal : ¬ ClauseSat a C := by
      rintro ⟨⟨y, b⟩, hl, hs⟩
      simp only [LitSat, a] at hs
      cases b
      · have : (y, true) ∉ C := fun h => hC ⟨y, h, hl⟩
        simp [this] at hs
      · simp [hl] at hs
    have : ¬ CNFSat a Φ := fun h => hfal (himp a h)
    simp only [CNFSat, not_forall] at this
    obtain ⟨D, hD, hDs⟩ := this
    refine ⟨D, ?_, derivable_ax Φ D hD⟩
    intro ⟨y, b⟩ hl
    have hy : y ∈ cnfVars Φ := by
      simp only [cnfVars, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨D, hD, (y, b), hl, rfl⟩
    obtain ⟨⟨y', c⟩, hc, hyy⟩ := Finset.mem_image.1 (hsub hy)
    simp only at hyy; subst hyy
    have hns : ¬ LitSat a (y', b) := fun h => hDs ⟨_, hl, h⟩
    simp only [LitSat, a] at hns
    cases c
    · have : (y', true) ∉ C := fun h => hC ⟨y', h, hc⟩
      simp only [this, if_false] at hns
      cases b
      · exact hc
      · simp at hns
    · simp only [hc, if_true] at hns
      cases b
      · simp at hns
      · exact hc
  | succ k ih =>
    intro C hk hC himp
    obtain ⟨x, hx⟩ : (cnfVars Φ \ C.image Prod.fst).Nonempty := by
      rw [← Finset.card_pos, hk]; omega
    rw [Finset.mem_sdiff] at hx
    have hxt : (x, true) ∉ C := fun h => hx.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
    have hxf : (x, false) ∉ C := fun h => hx.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
    have hcard : ∀ b : Bool, (cnfVars Φ \ (insert (x, b) C).image Prod.fst).card = k := by
      intro b
      have : cnfVars Φ \ (insert (x, b) C).image Prod.fst =
          (cnfVars Φ \ C.image Prod.fst).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.image_insert, Finset.mem_insert,
          Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hx), hk]; rfl
    have htaut : ∀ b : Bool, ¬ IsTautology (insert (x, b) C) := by
      intro b ⟨y, h1, h2⟩
      rw [Finset.mem_insert] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp at h1 h2; rw [h1.2] at h2; cases h2.2
      · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1; exact hxf h2
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2; exact hxt h1
      · exact hC ⟨y, h1, h2⟩
    have himp' : ∀ b : Bool, ∀ a : α → Bool, CNFSat a Φ → ClauseSat a (insert (x, b) C) := by
      intro b a ha
      obtain ⟨l, hl, hs⟩ := himp a ha
      exact ⟨l, Finset.mem_insert_of_mem hl, hs⟩
    obtain ⟨C₁, hC₁, hd₁⟩ := ih (insert (x, true) C) (hcard true) (htaut true) (himp' true)
    obtain ⟨C₂, hC₂, hd₂⟩ := ih (insert (x, false) C) (hcard false) (htaut false) (himp' false)
    by_cases h1 : (x, true) ∈ C₁
    · by_cases h2 : (x, false) ∈ C₂
      · refine ⟨C₁.erase (x, true) ∪ C₂.erase (x, false), ?_,
          derivable_res Φ C₁ C₂ _ hd₁ hd₂ ⟨x, h1, h2, rfl⟩⟩
        intro l hl
        rcases Finset.mem_union.1 hl with hl | hl
        · have := Finset.mem_erase.1 hl
          have h3 := hC₁ this.2
          rw [Finset.mem_insert] at h3
          rcases h3 with h3 | h3
          · exact absurd h3 this.1
          · exact h3
        · have := Finset.mem_erase.1 hl
          have h3 := hC₂ this.2
          rw [Finset.mem_insert] at h3
          rcases h3 with h3 | h3
          · exact absurd h3 this.1
          · exact h3
      · refine ⟨C₂, ?_, hd₂⟩
        intro l hl
        have h3 := hC₂ hl
        rw [Finset.mem_insert] at h3
        rcases h3 with h3 | h3
        · subst h3; exact absurd hl h2
        · exact h3
    · refine ⟨C₁, ?_, hd₁⟩
      intro l hl
      have h3 := hC₁ hl
      rw [Finset.mem_insert] at h3
      rcases h3 with h3 | h3
      · subst h3; exact absurd hl h1
      · exact h3
end COMPAux
open COMPAux in
theorem solution {α : Type} (Φ : CNF α) (C : Clause α)
    (hC : ¬ IsTautology C) (himp : ∀ a : α → Bool, CNFSat a Φ → ClauseSat a C) :
    ∃ π : List (Clause α), IsDerivation Φ π ∧ (∃ C' ⊆ C, π.getLast? = some C') ∧
      π.length ≤ 4 ^ numVars Φ := by
  obtain ⟨C', hC', hd⟩ := complete_aux Φ _ C rfl hC himp
  obtain ⟨π, h1, h2, h3⟩ := bounded_of_derivable Φ C' hd
  exact ⟨π, h1, ⟨C', hC', h2⟩, h3⟩
