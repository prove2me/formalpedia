-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S1_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:40:36.587999+00:00
-- url     : https://prove2.me/submissions/524991f4-a3ff-43ec-b0f6-24dd1db1e0f0

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_42.hex_0f.Thm_MajorityDepthThree_Exact_Cover_coverValue_basic
import Theorems.hex_bb.hex_a7.Thm_MajorityDepthThree_Exact_Cover_iso_bound
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
import Theorems.hex_d3.hex_b1.Thm_MajorityDepthThree_Exact_Cover_case_unit

set_option autoImplicit false

namespace MajorityDepthThree.Exact.EXIAux

open MajorityDepthThree.Exact
open scoped Classical

variable {α : Type} [DecidableEq α]

structure Cfg (V : Finset α) (F : CNF α) (xs : Fin 3 → α) (P : Fin 3 → Finset α) : Prop where
  hv : ValidCNF V F
  hm : Monotone F
  hw : Width 3 F
  h3 : ∀ e ∈ F, e.1.card = 3
  hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1
  xinj : Function.Injective xs
  Pcard : ∀ j, (P j).card = 2
  Pdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k)
  xP : ∀ j k, xs j ∉ P k
  C0 : ((Finset.univ.image xs), (∅ : Finset α)) ∈ F
  arm : ∀ j, (insert (xs j) (P j), (∅ : Finset α)) ∈ F
  xonly : ∀ c ∈ F, ∀ j, xs j ∈ c.1 →
    c = (Finset.univ.image xs, ∅) ∨ c = (insert (xs j) (P j), ∅)

variable {V : Finset α} {F : CNF α} {xs : Fin 3 → α} {P : Fin 3 → Finset α}

lemma Cfg.xV (hc : Cfg V F xs P) (j : Fin 3) : xs j ∈ V :=
  (hc.hv _ (hc.arm j)).1 (Finset.mem_insert_self _ _)

lemma Cfg.PV (hc : Cfg V F xs P) (j : Fin 3) : P j ⊆ V :=
  fun y hy => (hc.hv _ (hc.arm j)).1 (Finset.mem_insert_of_mem hy)

lemma Cfg.xnotPK (hc : Cfg V F xs P) (j : Fin 3) (K : Fin 3 → Bool) :
    xs j ∉ (Finset.univ.filter (fun k => K k = true)).biUnion P := by
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro k _ h; exact hc.xP j k h

/-- The restriction `ρ_{A,K}`. -/
noncomputable def RA (hc : Cfg V F xs P) (A K : Fin 3 → Bool) : Restriction V where
  pos := (Finset.univ.filter (fun j => A j = true)).image xs
  neg := (Finset.univ.filter (fun j => A j = false)).image xs ∪
    (Finset.univ.filter (fun j => K j = true)).biUnion P
  pos_sub := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hc.xV j
  neg_sub := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact hc.xV j
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      exact hc.PV j hj
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hx' with h | h
    · obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
      have := hc.xinj hkj
      subst this
      simp at hj hk
      rw [hj] at hk; exact Bool.noConfusion hk
    · exact hc.xnotPK j K h
  extra := ∅
  extra_valid := by intro c hc; simp at hc

lemma RA_support (hc : Cfg V F xs P) (A K : Fin 3 → Bool) :
    (RA hc A K).support = Finset.univ.image xs ∪
      (Finset.univ.filter (fun j => K j = true)).biUnion P := by
  ext x
  simp only [Restriction.support, RA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ | h)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr h
  · rintro (⟨j, rfl⟩ | h)
    · cases hA : A j
      · exact Or.inr (Or.inl ⟨j, hA, rfl⟩)
      · exact Or.inl ⟨j, hA, rfl⟩
    · exact Or.inr (Or.inr h)

lemma mem_trans_hit (hc : Cfg V F xs P) {S : Finset α} (hS : S ∈ transversals V F)
    {c : Clause α} (hcF : c ∈ F) : (S ∩ c.1).Nonempty := by
  unfold transversals at hS
  rw [Finset.mem_filter] at hS
  rcases hS.2 c hcF with h | h
  · exact h
  · rw [hc.hm c hcF] at h; simp at h

lemma trans_sub {S : Finset α} (hS : S ∈ transversals V F) : S ⊆ V := by
  unfold transversals at hS
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1

/-- Clauses with no `xs`-variable. -/
lemma noX_of (hc : Cfg V F xs P) {c : Clause α} (hcF : c ∈ F) {y : α} (j : Fin 3)
    (hyP : y ∈ P j) (hyc : y ∈ c.1) (hne : c ≠ (insert (xs j) (P j), ∅)) :
    ∀ k, xs k ∉ c.1 := by
  intro k hk
  rcases hc.xonly c hcF k hk with h | h
  · rw [h] at hyc
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hyc
    exact hc.xP m j hyP
  · rw [h] at hyc
    rcases Finset.mem_insert.mp hyc with h' | h'
    · subst h'; exact hc.xP k j hyP
    · by_cases hkj : k = j
      · subst hkj; exact hne h
      · exact Finset.disjoint_left.mp (hc.Pdisj k j hkj) h' hyP

lemma compat (hc : Cfg V F xs P) (A K : Fin 3 → Bool) (S : Finset α)
    (hS : S ∈ transversals V F) (hA : ∃ j, A j = true)
    (h1 : ∀ j, A j = true → xs j ∈ S)
    (h2 : ∀ j, A j = false → (S ∩ P j).Nonempty)
    (h3 : ∀ j, K j = true → Disjoint S (P j)) :
    Compatible (transversals V F) (RA hc A K) S ∧
    (S ∩ (RA hc A K).neg).card =
      (Finset.univ.filter (fun j => A j = false ∧ xs j ∈ S)).card := by
  have hPK : ∀ y ∈ S, y ∉ (Finset.univ.filter (fun j => K j = true)).biUnion P := by
    intro y hy h
    obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.mp h
    simp at hk
    exact Finset.disjoint_left.mp (h3 k hk) hy hyk
  refine ⟨?_, ?_⟩
  · apply Cover.compatible_of_hits V F hc.hv hc.hm (RA hc A K) S hS
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp at hj; exact h1 j hj
    · intro c hcF hdis
      rw [RA_support]
      by_cases hX : ∃ k, xs k ∈ c.1
      · obtain ⟨k, hk⟩ := hX
        rcases hc.xonly c hcF k hk with h | h
        · exfalso
          obtain ⟨j, hj⟩ := hA
          exact Finset.disjoint_left.mp hdis
            (by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
            (Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩)
        · cases hAk : A k
          · obtain ⟨y, hy⟩ := h2 k hAk
            rw [Finset.mem_inter] at hy
            refine ⟨y, by rw [h]; exact Finset.mem_insert_of_mem hy.2, hy.1, ?_⟩
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
              not_exists]
            exact ⟨fun m hm => hc.xP m k (hm ▸ hy.2), hPK y hy.1⟩
          · exfalso
            exact Finset.disjoint_left.mp hdis hk (Finset.mem_image.mpr ⟨k, by simp [hAk], rfl⟩)
      · push Not at hX
        obtain ⟨y, hy⟩ := mem_trans_hit hc hS hcF
        rw [Finset.mem_inter] at hy
        refine ⟨y, hy.2, hy.1, ?_⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists]
        exact ⟨fun m hm => hX m (hm ▸ hy.2), hPK y hy.1⟩
    · intro c hc'; simp [RA] at hc'
  · have : S ∩ (RA hc A K).neg =
        (Finset.univ.filter (fun j => A j = false ∧ xs j ∈ S)).image xs := by
      ext x
      simp only [RA, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, ⟨j, hj, rfl⟩ | h⟩
        · exact ⟨j, ⟨hj, hxS⟩, rfl⟩
        · exact absurd h (hPK x hxS)
      · rintro ⟨j, ⟨hj, hjS⟩, rfl⟩
        exact ⟨hjS, Or.inl ⟨j, hj, rfl⟩⟩
    rw [this, Finset.card_image_of_injective _ hc.xinj]


def act (F : CNF α) (xs : Fin 3 → α) (y : α) : Prop := ∃ c ∈ F, y ∈ c.1 ∧ ∀ k, xs k ∉ c.1

noncomputable def alph (F : CNF α) (xs : Fin 3 → α) (P : Fin 3 → Finset α) (j : Fin 3) : ℕ :=
  ((P j).filter (fun y => act F xs y)).card

lemma mem_restrict (ρ : Restriction V) (he : ρ.extra = ∅) (c' : Clause α) :
    c' ∈ restrictCNF F ρ ↔ ∃ c ∈ F, (Disjoint c.1 ρ.pos ∧ Disjoint c.2 ρ.neg) ∧
      (c.1 \ ρ.support, c.2 \ ρ.support) = c' := by
  unfold restrictCNF
  rw [he]
  simp only [Finset.union_empty, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h2, h3⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩⟩

lemma PK_mem {K : Fin 3 → Bool} {y : α} :
    y ∈ (Finset.univ.filter (fun j => K j = true)).biUnion P ↔ ∃ j, K j = true ∧ y ∈ P j := by
  simp

lemma pos_mem {hc : Cfg V F xs P} {A K : Fin 3 → Bool} {x : α} :
    x ∈ (RA hc A K).pos ↔ ∃ j, A j = true ∧ xs j = x := by
  simp [RA]

lemma P_inj (hc : Cfg V F xs P) {j k : Fin 3} {y : α} (hj : y ∈ P j) (hk : y ∈ P k) : j = k := by
  by_contra h
  exact Finset.disjoint_left.mp (hc.Pdisj j k h) hj hk

/-- Counting exposed 2-clauses. -/
lemma two_count (hc : Cfg V F xs P) (A K : Fin 3 → Bool) (hKA : ∀ j, K j = true → A j = true)
    (hsmall : ∀ c' ∈ restrictCNF F (RA hc A K), 2 ≤ c'.1.card) :
    (Finset.univ.filter (fun j => A j = false)).card +
      ∑ j ∈ Finset.univ.filter (fun j => K j = true), alph F xs P j ≤
      twoClauseCount (restrictCNF F (RA hc A K)) := by
  set ρ := RA hc A K with hρ
  set G := restrictCNF F ρ with hG
  have he : ρ.extra = ∅ := rfl
  have hsupp := RA_support hc A K
  rw [← hρ] at hsupp
  set PK := (Finset.univ.filter (fun j => K j = true)).biUnion P with hPK
  -- arms of unset centres
  have hT1 : ∀ j, A j = false → ((P j, (∅ : Finset α)) ∈ G) := by
    intro j hj
    rw [hG, mem_restrict ρ he]
    refine ⟨_, hc.arm j, ⟨?_, by simp⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxp
      rw [hρ, pos_mem] at hxp
      obtain ⟨k, hk, rfl⟩ := hxp
      rcases Finset.mem_insert.mp hx with h | h
      · rw [hc.xinj h] at hk; rw [hk] at hj; exact Bool.noConfusion hj
      · exact hc.xP k j h
    · simp only [Finset.empty_sdiff, Prod.mk.injEq, and_true]
      rw [hsupp]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, not_or, not_exists]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact absurd h.symm (h1 j)
        · exact h
      · intro hy
        refine ⟨Or.inr hy, fun m hm => hc.xP m j (hm ▸ hy), ?_⟩
        rw [PK_mem]
        rintro ⟨k, hk, hyk⟩
        have := P_inj hc hy hyk
        subst this
        rw [hKA _ hk] at hj; exact Bool.noConfusion hj
  -- active vars of zeroed arms
  set ActK := (Finset.univ.filter (fun j => K j = true)).biUnion
    (fun j => (P j).filter (fun y => act F xs y)) with hActK
  have hex : ∀ y ∈ ActK, ∃ c, c ∈ F ∧ y ∈ c.1 ∧ ∀ k, xs k ∉ c.1 := by
    intro y hy
    simp only [hActK, Finset.mem_biUnion, Finset.mem_filter] at hy
    obtain ⟨j, -, -, c, hcF, hyc, hX⟩ := hy
    exact ⟨c, hcF, hyc, hX⟩
  choose! oc hocF hocy hocX using hex
  have hyPK : ∀ y ∈ ActK, y ∈ PK := by
    intro y hy
    simp only [hActK, Finset.mem_biUnion, Finset.mem_filter] at hy
    obtain ⟨j, hj, hyj, -⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr hj, hyj⟩
  have hocG : ∀ y ∈ ActK, ((oc y).1 \ ρ.support, (oc y).2 \ ρ.support) ∈ G := by
    intro y hy
    rw [hG, mem_restrict ρ he]
    refine ⟨_, hocF y hy, ⟨?_, by rw [hc.hm _ (hocF y hy)]; simp⟩, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx hxp
    rw [hρ, pos_mem] at hxp
    obtain ⟨k, -, rfl⟩ := hxp
    exact hocX y hy k hx
  have hoc2 : ∀ y ∈ ActK, (oc y).1 \ ρ.support = (oc y).1.erase y := by
    intro y hy
    have hsub : (oc y).1 \ ρ.support ⊆ (oc y).1.erase y := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
      rintro rfl
      apply hx.2; rw [hsupp]; exact Finset.mem_union_right _ (hyPK x hy)
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem (hocy y hy), hc.h3 _ (hocF y hy)]
    exact hsmall _ (hocG y hy)
  have hoc2' : ∀ y ∈ ActK, (oc y).2 = ∅ := fun y hy => hc.hm _ (hocF y hy)
  -- the set of exposed clauses
  set T1 := (Finset.univ.filter (fun j => A j = false)).image (fun j => (P j, (∅ : Finset α)))
  set T2 := ActK.image (fun y => ((oc y).1.erase y, (∅ : Finset α)))
  have hsubG : T1 ∪ T2 ⊆ G.filter (fun c : Clause α => c.width = 2) := by
    intro c hcm
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hcm with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨hT1 j hj, by simp [Clause.width, hc.Pcard j]⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := hocG y hy
      rw [hoc2 y hy, hoc2' y hy, Finset.empty_sdiff] at this
      refine ⟨this, ?_⟩
      simp [Clause.width, Finset.card_erase_of_mem (hocy y hy), hc.h3 _ (hocF y hy)]
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, he2⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq, and_true] at he2
    have hne : oc y ≠ (insert (xs j) (P j), ∅) := by
      intro h; apply hocX y hy j; rw [h]; exact Finset.mem_insert_self _ _
    have := hc.hpair _ (hocF y hy) _ (hc.arm j) hne
    have hsub : P j ⊆ (oc y).1 ∩ (insert (xs j) (P j)) := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_of_mem hx⟩
      rw [← he2] at hx; exact (Finset.mem_erase.mp hx).2
    have := Finset.card_le_card hsub
    rw [hc.Pcard j] at this
    simp at *; omega
  have hcard1 : T1.card = (Finset.univ.filter (fun j => A j = false)).card := by
    apply Finset.card_image_of_injOn
    intro j _ k _ hjk
    simp only [Prod.mk.injEq, and_true] at hjk
    have hpos : (P j).Nonempty := by
      rw [← Finset.card_pos, hc.Pcard j]; norm_num
    obtain ⟨y, hy⟩ := hpos
    exact P_inj hc hy (hjk ▸ hy)
  have hcard2 : T2.card = ActK.card := by
    apply Finset.card_image_of_injOn
    intro y hy y' hy' hyy
    simp only [Prod.mk.injEq, and_true] at hyy
    by_contra hne
    by_cases hoc : oc y = oc y'
    · -- y' ∈ (oc y).erase y ⊆ complement of support
      have h1 : y' ∈ (oc y).1.erase y := by
        rw [Finset.mem_erase]; exact ⟨fun h => hne h.symm, hoc ▸ hocy y' hy'⟩
      rw [← hoc2 y hy] at h1
      apply (Finset.mem_sdiff.mp h1).2
      rw [hsupp]; exact Finset.mem_union_right _ (hyPK y' hy')
    · have := hc.hpair _ (hocF y hy) _ (hocF y' hy') hoc
      have hsub : (oc y).1.erase y ⊆ (oc y).1 ∩ (oc y').1 := by
        intro x hx
        refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, ?_⟩
        have : x ∈ (oc y').1.erase y' := by rw [← hyy]; exact hx
        exact (Finset.mem_erase.mp this).2
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hocy y hy), hc.h3 _ (hocF y hy)] at this
      omega
  have hcardA : ActK.card = ∑ j ∈ Finset.univ.filter (fun j => K j = true), alph F xs P j := by
    rw [hActK, Finset.card_biUnion]
    · rfl
    · intro j _ k _ hjk
      exact Finset.disjoint_filter_filter (hc.Pdisj j k hjk)
  unfold twoClauseCount
  calc _ = (T1 ∪ T2).card := by
          rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, hcardA]
    _ ≤ _ := Finset.card_le_card hsubG


lemma budget_facts : (∀ k, 1 / 2 < coverBudget k ∧ coverBudget k ≤ 1) ∧
    (∀ k l, k ≤ l → coverBudget l ≤ coverBudget k) ∧ 0 < p := by
  obtain ⟨-, -, -, -, -, hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, ha, -⟩ :=
    Cover.constants
  exact ⟨hb, ha, hp⟩

lemma resid (hc : Cfg V F xs P) (hIH : CoverIH α V.card) (A K : Fin 3 → Bool)
    (hKA : ∀ j, K j = true → A j = true) :
    coverValue (transversals (V \ (RA hc A K).support) (restrictCNF F (RA hc A K))) r q ≤
      (isoFactor ^ (∑ j ∈ Finset.univ.filter (fun j => A j = true ∧ K j = false),
          (2 - alph F xs P j)) *
        coverBudget ((Finset.univ.filter (fun j => A j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => K j = true), alph F xs P j)) *
      p ^ (V \ (RA hc A K).support).card := by
  obtain ⟨hcb, hanti, hp⟩ := budget_facts
  set ρ := RA hc A K with hρ
  set G := restrictCNF F ρ with hG
  have he : ρ.extra = ∅ := rfl
  have hsupp := RA_support hc A K
  rw [← hρ] at hsupp
  set W := V \ ρ.support with hW
  set s := (Finset.univ.filter (fun j => A j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => K j = true), alph F xs P j with hs
  have hGf : ∀ c' ∈ G, c'.2 = ∅ ∧ c'.1 ⊆ W ∧ c'.1.card ≤ 3 ∧
      ∃ c ∈ F, Disjoint c.1 ρ.pos ∧ c'.1 = c.1 \ ρ.support := by
    intro c' hc'
    rw [hG, mem_restrict ρ he] at hc'
    obtain ⟨c, hcF, ⟨hd, -⟩, rfl⟩ := hc'
    refine ⟨by simp [hc.hm c hcF], ?_, ?_, c, hcF, hd, rfl⟩
    · exact Finset.sdiff_subset_sdiff (hc.hv c hcF).1 (le_refl _)
    · calc (c.1 \ ρ.support).card ≤ c.1.card := Finset.card_le_card Finset.sdiff_subset
        _ = 3 := hc.h3 c hcF
        _ ≤ 3 := le_refl _
  have hmG : Monotone G := fun c' hc' => (hGf c' hc').1
  have hwG : Width 3 G := by
    intro c' hc'
    simp only [Clause.width, (hGf c' hc').1, Finset.card_empty, add_zero]
    exact (hGf c' hc').2.2.1
  -- isolated arm variables
  set I := (Finset.univ.filter (fun j => A j = true ∧ K j = false)).biUnion
    (fun j => (P j).filter (fun y => ¬ act F xs y)) with hI
  have hImem : ∀ y ∈ I, ∃ j, A j = true ∧ K j = false ∧ y ∈ P j ∧ ¬ act F xs y := by
    intro y hy
    simp only [hI, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨j, ⟨hA, hK⟩, hyP, hna⟩ := hy
    exact ⟨j, hA, hK, hyP, hna⟩
  have hIW : I ⊆ W := by
    intro y hy
    obtain ⟨j, -, hK, hyP, -⟩ := hImem y hy
    refine Finset.mem_sdiff.mpr ⟨hc.PV j hyP, ?_⟩
    rw [hsupp]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    refine ⟨fun m hm => hc.xP m j (hm ▸ hyP), ?_⟩
    rw [PK_mem]
    rintro ⟨k, hk, hyk⟩
    have := P_inj hc hyP hyk
    subst this
    rw [hK] at hk; exact Bool.noConfusion hk
  have hiso : ∀ c' ∈ G, Disjoint c'.1 I := by
    intro c' hc'
    obtain ⟨-, -, -, c, hcF, hd, hc'1⟩ := hGf c' hc'
    rw [Finset.disjoint_left]
    intro y hyc hyI
    obtain ⟨j, hA, -, hyP, hna⟩ := hImem y hyI
    rw [hc'1] at hyc
    have hyc1 := (Finset.mem_sdiff.mp hyc).1
    by_cases hX : ∀ k, xs k ∉ c.1
    · exact hna ⟨c, hcF, hyc1, hX⟩
    · push Not at hX
      obtain ⟨k, hk⟩ := hX
      rcases hc.xonly c hcF k hk with h | h
      · rw [h] at hyc1
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hyc1
        exact hc.xP m j hyP
      · rw [h] at hyc1
        rcases Finset.mem_insert.mp hyc1 with h' | h'
        · subst h'; exact hc.xP k j hyP
        · have := P_inj hc h' hyP
          subst this
          exact Finset.disjoint_left.mp hd hk (by rw [hρ, pos_mem]; exact ⟨k, hA, rfl⟩)
  have hIcard : I.card = ∑ j ∈ Finset.univ.filter (fun j => A j = true ∧ K j = false),
      (2 - alph F xs P j) := by
    rw [hI, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      have := Finset.card_filter_add_card_filter_not (s := P j) (fun y => act F xs y)
      rw [hc.Pcard j] at this
      unfold alph
      omega
    · intro j _ k _ hjk
      exact Finset.disjoint_filter_filter (hc.Pdisj j k hjk)
  have hvW : ValidCNF W G := by
    intro c' hc'
    refine ⟨(hGf c' hc').2.1, by rw [(hGf c' hc').1]; exact Finset.empty_subset _, ?_⟩
    rw [(hGf c' hc').1]; exact Finset.disjoint_empty_right _
  have hvWI : ValidCNF (W \ I) G := by
    intro c' hc'
    refine ⟨?_, by rw [(hGf c' hc').1]; exact Finset.empty_subset _, ?_⟩
    · intro y hy
      exact Finset.mem_sdiff.mpr ⟨(hGf c' hc').2.1 hy,
        fun hyI => Finset.disjoint_left.mp (hiso c' hc') hy hyI⟩
    · rw [(hGf c' hc').1]; exact Finset.disjoint_empty_right _
  have hlt : (W \ I).card < V.card := by
    apply lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
    apply Finset.card_lt_card
    refine ⟨Finset.sdiff_subset, fun h => ?_⟩
    have := h (hc.xV 0)
    apply (Finset.mem_sdiff.mp this).2
    rw [hsupp]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hIH' : CoverIH α (W \ I).card := fun V' F' h => hIH V' F' (lt_trans h hlt)
  have hpow : 0 ≤ p ^ (W \ I).card := pow_nonneg hp.le _
  have hb : coverValue (transversals (W \ I) G) r q ≤ coverBudget s * p ^ (W \ I).card := by
    by_cases hsm : ∃ c' ∈ G, c'.1.card ≤ 1
    · obtain ⟨c', hc', hcard⟩ := hsm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · have hT : transversals (W \ I) G = ∅ := by
          unfold transversals
          apply Finset.filter_false_of_mem
          intro S _ hS
          rcases hS c' hc' with h | h
          · rw [Finset.card_eq_zero.mp h0] at h; simp at h
          · rw [(hGf c' hc').1] at h; simp at h
        have := (Cover.coverValue_basic (transversals (W \ I) G)).2.2
        rw [hT, Finset.sum_empty] at this
        rw [hT]
        exact le_trans this (mul_nonneg (le_trans (by norm_num) (hcb s).1.le) hpow)
      · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hc'eq : c' = (({y} : Finset α), (∅ : Finset α)) := by
          rw [← hy, ← (hGf c' hc').1]
        rw [hc'eq] at hc'
        have := Cover.case_unit (W \ I) G hvWI hmG hwG hIH' y hc'
        exact le_trans this (mul_le_mul_of_nonneg_right (hcb s).1.le hpow)
    · push Not at hsm
      have h2 := two_count hc A K hKA (fun c' hc' => hsm c' hc')
      have := hIH (W \ I) G hlt hvWI hmG hwG
      exact le_trans this (mul_le_mul_of_nonneg_right (hanti _ _ h2) hpow)
  have := Cover.iso_bound W I G hvW hmG hIW hiso (coverBudget s)
    (le_trans (by norm_num) (hcb s).1.le) hb
  rw [hIcard] at this
  exact this

def tA : Fin 19 → Fin 3 → Bool := ![![true, false, false], ![false, true, false],
  ![false, false, true], ![true, true, false], ![true, true, false], ![true, false, true],
  ![true, false, true], ![false, true, true], ![false, true, true],
  ![true, true, false], ![true, false, true], ![false, true, true],
  ![true, true, true], ![true, true, true], ![true, true, true],
  ![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true]]

def tK : Fin 19 → Fin 3 → Bool := ![![false, false, false], ![false, false, false],
  ![false, false, false], ![true, false, false], ![false, true, false], ![true, false, false],
  ![false, false, true], ![false, true, false], ![false, false, true],
  ![true, true, false], ![true, false, true], ![false, true, true],
  ![true, false, false], ![false, true, false], ![false, false, true],
  ![true, true, false], ![true, false, true], ![false, true, true], ![true, true, true]]

noncomputable def lamG (x y : ℝ) : Fin 19 → ℝ := ![1, 1, 1, x, x, x, x, x, x, y, y, y,
  x ^ 2, x ^ 2, x ^ 2, x * y, x * y, x * y, 3 * x]

noncomputable def lam : Fin 19 → ℝ := lamG (1 - q) (2 * q - 1)

lemma tKA : ∀ i j, tK i j = true → tA i j = true := by decide

lemma tAne : ∀ i, ∃ j, tA i j = true := by decide

noncomputable def cbU (s : ℕ) : ℝ :=
  if s = 0 then 1 else if s = 1 then 0.845 else if s = 2 then 0.7141 else 0.6124

lemma lamG_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Fin 19) : 0 ≤ lamG x y i := by
  fin_cases i <;> simp [lamG] <;> positivity

lemma lamG_mono (x y x' y' : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y')
    (i : Fin 19) : lamG x y i ≤ lamG x' y' i := by
  fin_cases i <;> simp [lamG] <;> first | linarith | (gcongr <;> linarith)

lemma cb_le (s : ℕ) : coverBudget s ≤ cbU s := by
  obtain ⟨hq2, hpq, hrq, hrp, hq, hp, hr, hqlo, hqhi, hplo, hphi, h0, h1, h2, h3, -⟩ :=
    Cover.constants
  unfold coverBudget cbU
  split_ifs
  · rw [h0]
  · rw [h1, div_le_iff₀ (by linarith)]; nlinarith
  · rw [h2, h1]
    have : 1 / (2 - q) ≤ 0.845 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h'' : 0 < 2 - q := by linarith
    have h' : 0 ≤ 1 / (2 - q) := by positivity
    nlinarith
  · rw [h3, hrp]; linarith

lemma cb_nonneg (s : ℕ) : 0 ≤ coverBudget s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ :=
    Cover.constants
  linarith [(hb s).1]

lemma numeric (a : Fin 3 → ℕ) (ha : ∀ j, a j ≤ 2) :
    ∑ i : Fin 19, lam i *
      (isoFactor ^ (∑ j ∈ Finset.univ.filter (fun j => tA i j = true ∧ tK i j = false),
          (2 - a j)) *
        coverBudget ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j)) *
      (1 / 2 : ℝ) ^ (Finset.univ.filter (fun j => tA i j = true)).card *
      q ^ ((Finset.univ.filter (fun j => tA i j = false)).card +
        2 * (Finset.univ.filter (fun j => tK i j = true)).card) ≤ 1 := by
  obtain ⟨hq2, hpq, hrq, hrp, hq, hp, hr, hqlo, hqhi, -, -, -, -, -, -, -, -, -, -, hiso,
    hiso0, hiso1, -⟩ := Cover.constants
  have hstep : ∀ i : Fin 19, lam i *
      (isoFactor ^ (∑ j ∈ Finset.univ.filter (fun j => tA i j = true ∧ tK i j = false),
          (2 - a j)) *
        coverBudget ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j)) *
      (1 / 2 : ℝ) ^ (Finset.univ.filter (fun j => tA i j = true)).card *
      q ^ ((Finset.univ.filter (fun j => tA i j = false)).card +
        2 * (Finset.univ.filter (fun j => tK i j = true)).card) ≤
      lamG 0.1836 0.633 i *
      ((0.90825 : ℝ) ^ (∑ j ∈ Finset.univ.filter (fun j => tA i j = true ∧ tK i j = false),
          (2 - a j)) *
        cbU ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j)) *
      (1 / 2 : ℝ) ^ (Finset.univ.filter (fun j => tA i j = true)).card *
      (0.8165 : ℝ) ^ ((Finset.univ.filter (fun j => tA i j = false)).card +
        2 * (Finset.univ.filter (fun j => tK i j = true)).card) := by
    intro i
    have hl0 : 0 ≤ lam i := lamG_nonneg _ _ (by linarith) (by linarith) i
    have hl : lam i ≤ lamG 0.1836 0.633 i :=
      lamG_mono _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) i
    have hcb := cb_le ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j)
    have hcb0 := cb_nonneg ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j)
    have hb : isoFactor ≤ 0.90825 := by rw [hiso]; linarith
    have hU0 : 0 ≤ lamG 0.1836 0.633 i := lamG_nonneg _ _ (by norm_num) (by norm_num) i
    have hcU0 : 0 ≤ cbU ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), a j) := le_trans hcb0 hcb
    gcongr
    all_goals first
      | exact hU0
      | exact mul_nonneg (mul_nonneg hU0 (mul_nonneg (by positivity) hcU0)) (by positivity)
  refine le_trans (Finset.sum_le_sum (fun i _ => hstep i)) ?_
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter, Finset.card_filter]
  simp [tA, tK, lamG, cbU]
  generalize a 0 = x0 at *
  generalize a 1 = x1 at *
  generalize a 2 = x2 at *
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> norm_num


def good (A K s h : Fin 3 → Bool) : Prop :=
  ∀ j, (A j = true → s j = true) ∧ (A j = false → h j = true) ∧ (K j = true → h j = false)

set_option maxHeartbeats 0 in
lemma cov_bool (s0 s1 s2 h0 h1 h2 : Bool) (hne : s0 = true ∨ s1 = true ∨ s2 = true)
    (hh0 : s0 = false → h0 = true) (hh1 : s1 = false → h1 = true)
    (hh2 : s2 = false → h2 = true) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun i => good (tA i) (tK i) ![s0, s1, s2] ![h0, h1, h2]),
      lam i * q ^ (Finset.univ.filter (fun j => tA i j = false ∧ ![s0, s1, s2] j = true)).card := by
  obtain ⟨hq2, -, -, -, hq, -, -, hqlo, hqhi, -⟩ := Cover.constants
  have hq3 : q ^ 3 = 2 / 3 * q := by rw [pow_succ, hq2]
  have hq4 : q ^ 4 = 4 / 9 := by nlinarith
  rw [Finset.sum_filter]
  cases s0 <;> cases s1 <;> cases s2 <;> cases h0 <;> cases h1 <;> cases h2 <;>
    simp at hne hh0 hh1 hh2 <;>
    simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    simp [good, Fin.forall_fin_succ, tA, tK, lam, lamG] <;>
    nlinarith [hq2, hq3, hq4]


lemma pos_card (hc : Cfg V F xs P) (A K : Fin 3 → Bool) :
    (RA hc A K).pos.card = (Finset.univ.filter (fun j => A j = true)).card :=
  Finset.card_image_of_injective _ hc.xinj

lemma neg_card (hc : Cfg V F xs P) (A K : Fin 3 → Bool) :
    (RA hc A K).neg.card = (Finset.univ.filter (fun j => A j = false)).card +
      2 * (Finset.univ.filter (fun j => K j = true)).card := by
  show ((Finset.univ.filter (fun j => A j = false)).image xs ∪
    (Finset.univ.filter (fun j => K j = true)).biUnion P).card = _
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hc.xinj,
    Finset.card_biUnion]
  · simp only [hc.Pcard, Finset.sum_const, smul_eq_mul]; ring
  · intro j _ k _ hjk; exact hc.Pdisj j k hjk
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hc.xnotPK j K hx'

lemma alph_le (hc : Cfg V F xs P) (j : Fin 3) : alph F xs P j ≤ 2 := by
  unfold alph; rw [← hc.Pcard j]; exact Finset.card_filter_le _ _

lemma fin3_eta {β : Type} (f : Fin 3 → β) : ![f 0, f 1, f 2] = f := by
  funext j; fin_cases j <;> rfl

lemma two_of_card {β : Type} [DecidableEq β] {s : Finset β} (hs : s.card ≤ 2) {u v w : β}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) (hw : w ∈ s) : w = u ∨ w = v := by
  by_contra h
  push Not at h
  have : ({u, v, w} : Finset β) ⊆ s := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have h3 := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem (by simp [huv, h.1.symm]),
    Finset.card_pair (Ne.symm h.2)] at h3
  omega

lemma cover_main (hc : Cfg V F xs P) (hIH : CoverIH α V.card) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  obtain ⟨-, -, -, -, hq, hp, -, hqlo, hqhi, -⟩ := Cover.constants
  have hbound := Cover.restriction_cover_bound V F hc.hv (k := 19)
    (fun i => RA hc (tA i) (tK i)) lam
    (fun i => isoFactor ^ (∑ j ∈ Finset.univ.filter (fun j => tA i j = true ∧ tK i j = false),
          (2 - alph F xs P j)) *
        coverBudget ((Finset.univ.filter (fun j => tA i j = false)).card +
          ∑ j ∈ Finset.univ.filter (fun j => tK i j = true), alph F xs P j))
    (fun i => lamG_nonneg _ _ (by linarith) (by linarith) i) ?_
    (fun i => resid hc hIH (tA i) (tK i) (tKA i))
  · refine le_trans hbound ?_
    have hn := numeric (alph F xs P) (alph_le hc)
    simp only [pos_card, neg_card]
    calc _ ≤ 1 * p ^ V.card := by gcongr
      _ = _ := one_mul _
  · intro S hS
    set sb : Fin 3 → Bool := fun j => decide (xs j ∈ S) with hsb
    set hb : Fin 3 → Bool := fun j => decide ((S ∩ P j).Nonempty) with hhb
    have harmhit : ∀ j, xs j ∉ S → (S ∩ P j).Nonempty := by
      intro j hj
      obtain ⟨y, hy⟩ := mem_trans_hit hc hS (hc.arm j)
      rw [Finset.mem_inter] at hy
      rcases Finset.mem_insert.mp hy.2 with h | h
      · exact absurd (h ▸ hy.1) hj
      · exact ⟨y, Finset.mem_inter.mpr ⟨hy.1, h⟩⟩
    have hcb := cov_bool (sb 0) (sb 1) (sb 2) (hb 0) (hb 1) (hb 2) ?_ ?_ ?_ ?_
    rotate_left
    · obtain ⟨y, hy⟩ := mem_trans_hit hc hS hc.C0
      rw [Finset.mem_inter] at hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy.2
      have key : ∀ j : Fin 3, xs j ∈ S → xs 0 ∈ S ∨ xs 1 ∈ S ∨ xs 2 ∈ S := by
        intro j; fin_cases j <;> simp (config := { contextual := true })
      simpa [hsb] using key j hy.1
    · intro h; simp only [hsb, hhb, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
      exact harmhit 0 h
    · intro h; simp only [hsb, hhb, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
      exact harmhit 1 h
    · intro h; simp only [hsb, hhb, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
      exact harmhit 2 h
    rw [fin3_eta sb, fin3_eta hb] at hcb
    refine le_trans hcb ?_
    have hgood : ∀ i, good (tA i) (tK i) sb hb →
        Compatible (transversals V F) (RA hc (tA i) (tK i)) S ∧
        (S ∩ (RA hc (tA i) (tK i)).neg).card =
          (Finset.univ.filter (fun j => tA i j = false ∧ sb j = true)).card := by
      intro i hg
      have := compat hc (tA i) (tK i) S hS (tAne i)
        (fun j hj => by simpa [hsb] using (hg j).1 hj)
        (fun j hj => by simpa [hhb] using (hg j).2.1 hj)
        (fun j hj => by
          have := (hg j).2.2 hj
          simp only [hhb, decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty] at this
          exact Finset.disjoint_iff_inter_eq_empty.mpr this)
      refine ⟨this.1, ?_⟩
      rw [this.2]
      congr 1
      ext j; simp [hsb]
    calc ∑ i ∈ Finset.univ.filter (fun i => good (tA i) (tK i) sb hb),
          lam i * q ^ (Finset.univ.filter (fun j => tA i j = false ∧ sb j = true)).card
        = ∑ i ∈ Finset.univ.filter (fun i => good (tA i) (tK i) sb hb),
          lam i * q ^ (S ∩ (RA hc (tA i) (tK i)).neg).card := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(hgood i (Finset.mem_filter.mp hi).2).2]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hgood i (Finset.mem_filter.mp hi).2).1⟩
          · intro i _ _
            exact mul_nonneg (lamG_nonneg _ _ (by linarith) (by linarith) i)
              (pow_nonneg hq.le _)



section Build
variable {a b c d e f g h i : α}

lemma b_xinj (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → α) := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp_all [eq_comm]

lemma b_disj2 {u v w x : α} (huw : u ≠ w) (hux : u ≠ x) (hvw : v ≠ w) (hvx : v ≠ x) :
    Disjoint ({u, v} : Finset α) {w, x} := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
  rcases hy with rfl | rfl <;> rcases hy' with h | h
  · exact huw h
  · exact hux h
  · exact hvw h
  · exact hvx h

lemma b_notin2 {u w x : α} (huw : u ≠ w) (hux : u ≠ x) : u ∉ ({w, x} : Finset α) := by
  simp [huw, hux]

end Build

end MajorityDepthThree.Exact.EXIAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.EXIAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (a b c d e f g h i : α) (hdist : [a, b, c, d, e, f, g, h, i].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, d, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({b, f, g} : Finset α), (∅ : Finset α)) ∈ F)
    (h4 : (({c, h, i} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf, hag, hah, hai⟩, ⟨hbc, hbd, hbe, hbf, hbg, hbh, hbi⟩,
    ⟨hcd, hce, hcf, hcg, hch, hci⟩, ⟨hde, hdf, hdg, hdh, hdi⟩, ⟨hef, heg, heh, hei⟩,
    ⟨hfg, hfh, hfi⟩, ⟨hgh, hgi⟩, hhi⟩ := hdist
  have hX : Finset.univ.image (![a, b, c] : Fin 3 → α) = {a, b, c} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  have harm : ∀ j : Fin 3, (insert ((![a, b, c] : Fin 3 → α) j)
      ((![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) j), (∅ : Finset α)) ∈ F := by
    intro j; fin_cases j
    · exact h2
    · exact h3'
    · exact h4
  have hPd : ∀ j k : Fin 3, j ≠ k → Disjoint ((![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) j)
      ((![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) k) := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact b_disj2 hdf hdg hef heg
    · exact b_disj2 hdh hdi heh hei
    · exact (b_disj2 hdf hdg hef heg).symm
    · exact absurd rfl hjk
    · exact b_disj2 hfh hfi hgh hgi
    · exact (b_disj2 hdh hdi heh hei).symm
    · exact (b_disj2 hfh hfi hgh hgi).symm
    · exact absurd rfl hjk
  have hxP : ∀ j k : Fin 3, (![a, b, c] : Fin 3 → α) j ∉
      (![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) k := by
    intro j k
    fin_cases j <;> fin_cases k
    · exact b_notin2 had hae
    · exact b_notin2 haf hag
    · exact b_notin2 hah hai
    · exact b_notin2 hbd hbe
    · exact b_notin2 hbf hbg
    · exact b_notin2 hbh hbi
    · exact b_notin2 hcd hce
    · exact b_notin2 hcf hcg
    · exact b_notin2 hch hci
  have hne : ∀ j : Fin 3, (Finset.univ.image (![a, b, c] : Fin 3 → α), (∅ : Finset α)) ≠
      (insert ((![a, b, c] : Fin 3 → α) j)
        ((![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) j), (∅ : Finset α)) := by
    intro j heq
    have := congrArg (fun z => z.1) heq
    simp only at this
    rw [hX] at this
    fin_cases j
    · have hb : b ∈ ({a, b, c} : Finset α) := by simp
      rw [this] at hb
      simp [Ne.symm hab, hbd, hbe] at hb
    · have ha : a ∈ ({a, b, c} : Finset α) := by simp
      rw [this] at ha
      simp [hab, haf, hag] at ha
    · have ha : a ∈ ({a, b, c} : Finset α) := by simp
      rw [this] at ha
      simp [hac, hah, hai] at ha
  have hcfg : Cfg V F ![a, b, c] ![{d, e}, {f, g}, {h, i}] := by
    refine ⟨hv, hm, hw, h3, hpair, b_xinj hab hac hbc, ?_, hPd, hxP, by rw [hX]; exact h1,
      harm, ?_⟩
    · intro j; fin_cases j
      · exact Finset.card_pair hde
      · exact Finset.card_pair hfg
      · exact Finset.card_pair hhi.1
    · intro cl hcl j hj
      have hC0 := h1
      rw [← hX] at hC0
      have hmem0 : (Finset.univ.image (![a, b, c] : Fin 3 → α), (∅ : Finset α)) ∈
          F.filter (fun e => (![a, b, c] : Fin 3 → α) j ∈ e.1) :=
        Finset.mem_filter.mpr ⟨hC0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hmem1 : (insert ((![a, b, c] : Fin 3 → α) j)
          ((![{d, e}, {f, g}, {h, i}] : Fin 3 → Finset α) j), (∅ : Finset α)) ∈
          F.filter (fun e => (![a, b, c] : Fin 3 → α) j ∈ e.1) :=
        Finset.mem_filter.mpr ⟨harm j, Finset.mem_insert_self _ _⟩
      exact two_of_card (hdeg _) hmem0 hmem1 (hne j) (Finset.mem_filter.mpr ⟨hcl, hj⟩)
  exact cover_main hcfg hIH
