-- Prove2me | solution 1 for HiddenPartition.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:52:24.138518+00:00
-- url     : https://prove2.me/submissions/a8064b38-5035-4575-8fbc-b8e6b8cf0630

import Mathlib
import Definitions.hex_7c.hex_70.Def_HiddenPartition_IsDomainPartition
import Definitions.hex_0c.hex_38.Def_HiddenPartition_IsLocallyCoherent

set_option linter.unusedSectionVars false

open HiddenPartition

namespace HiddenPartitionL35

variable {V A B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {k : ℕ}
  {G : SimpleGraph V} {dom : V → Fin k} {f : V → A → B}

lemma phi_mem_W (a : A) (v : V) : phi dom f a v ∈ W dom f a :=
  Finset.mem_image_of_mem _ (Finset.mem_univ v)

lemma mem_W_of_generates {a : A} {x y : Fin k × B} (h : Generates G dom f a s(x, y)) :
    x ∈ W dom f a ∧ y ∈ W dom f a := by
  obtain ⟨u, v, -, he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨phi_mem_W a u, phi_mem_W a v⟩
  · exact ⟨phi_mem_W a v, phi_mem_W a u⟩

lemma seed_eq {t : ℕ} (ht : 2 ≤ t) (hf : IsLocallyCoherent t G dom f) {a a' : A}
    {x y : Fin k × B} (hxy : x ≠ y) (hx : x ∈ W dom f a) (hy : y ∈ W dom f a)
    (hx' : x ∈ W dom f a') (hy' : y ∈ W dom f a') : a = a' := by
  by_contra hne
  have h1 := hf.2.2.1 ht a a' hne
  have hsub : ({x, y} : Finset (Fin k × B)) ⊆ W dom f a ∩ W dom f a' := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at this
  omega

lemma adj_gen {x y : Fin k × B} (h : (target G dom f).Adj x y) :
    ∃ a, Generates G dom f a s(x, y) := by
  obtain ⟨-, a, u, v, huv, rfl, rfl⟩ := h
  exact ⟨a, u, v, huv, rfl⟩

lemma tri {t : ℕ} (ht : 3 ≤ t) (hf : IsLocallyCoherent t G dom f) {x y z : Fin k × B}
    (hxy : (target G dom f).Adj x y) (hyz : (target G dom f).Adj y z)
    (hzx : (target G dom f).Adj z x) {a : A} (ha : Generates G dom f a s(x, y)) :
    z ∈ W dom f a := by
  let c : (target G dom f).Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hc : c.IsCycle := by
    have h1 := hxy.ne
    have h2 := hyz.ne
    have h3 := hzx.ne
    simp [c, SimpleGraph.Walk.cons_isCycle_iff, h1, h2, h3, h1.symm, h3.symm]
  obtain ⟨a', ha', -⟩ := hf.2.2.2 ht 3 le_rfl ht x c hc rfl
  have g1 := ha' s(x, y) (by simp [c])
  have g2 := ha' s(z, x) (by simp [c])
  have he := seed_eq (by omega) hf hxy.ne (mem_W_of_generates ha).1 (mem_W_of_generates ha).2
    (mem_W_of_generates g1).1 (mem_W_of_generates g1).2
  subst he
  exact (mem_W_of_generates g2).1

end HiddenPartitionL35

open HiddenPartitionL35 in
theorem solution {V A B : Type} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A]
    [Fintype B] [DecidableEq B] {k : ℕ} (G : SimpleGraph V) (dom : V → Fin k)
    (hdom : IsDomainPartition G dom) (hAB : Fintype.card A = Fintype.card B)
    (f : V → A → B) (t : ℕ) (ht : 3 ≤ t)
    (hf : IsLocallyCoherent t G dom f) :
    (∀ Q : Finset (Fin k × B), (target G dom f).IsClique (Q : Set (Fin k × B)) → 2 ≤ Q.card →
      ∃! a, Q ⊆ W dom f a) ∧
    (target G dom f).cliqueNum = G.cliqueNum := by
  have hinj := hf.2.1
  have key : ∀ Q : Finset (Fin k × B), (target G dom f).IsClique (Q : Set (Fin k × B)) →
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ a, Generates G dom f a s(x, y) → Q ⊆ W dom f a := by
    intro Q hQ x hx y hy hxy a ha z hz
    by_cases hzx : z = x
    · subst hzx; exact (mem_W_of_generates ha).1
    by_cases hzy : z = y
    · subst hzy; exact (mem_W_of_generates ha).2
    exact tri ht hf (hQ hx hy hxy) (hQ hy hz (Ne.symm hzy)) (hQ hz hx hzx) ha
  have part1 : ∀ Q : Finset (Fin k × B), (target G dom f).IsClique (Q : Set (Fin k × B)) →
      2 ≤ Q.card → ∃! a, Q ⊆ W dom f a := by
    intro Q hQ h2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    obtain ⟨a, ha⟩ := adj_gen (hQ hx hy hxy)
    have hQa := key Q hQ x hx y hy hxy a ha
    exact ⟨a, hQa, fun a' ha' => seed_eq (by omega) hf hxy (ha' hx) (ha' hy) (hQa hx) (hQa hy)⟩
  refine ⟨part1, le_antisymm ?_ ?_⟩
  · obtain ⟨Q, hQ⟩ := (target G dom f).exists_isNClique_cliqueNum
    rw [← hQ.card_eq]
    rcases Nat.lt_or_ge Q.card 2 with hlt | h2
    · interval_cases hc : Q.card
      · exact Nat.zero_le _
      · obtain ⟨x, -⟩ := Finset.card_eq_one.mp hc
        obtain ⟨v, -⟩ := hdom.1 x.1
        have hcl : G.IsClique (({v} : Finset V) : Set V) := by
          rw [Finset.coe_singleton]; exact G.isClique_singleton v
        have := SimpleGraph.IsClique.card_le_cliqueNum (tc := hcl)
        simpa using this
    · obtain ⟨a, hQa, -⟩ := part1 Q hQ.isClique h2
      set s := Finset.univ.filter (fun v => phi dom f a v ∈ Q) with hs
      have himg : s.image (phi dom f a) = Q := by
        ext z
        simp only [Finset.mem_image, hs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hz
          obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (hQa hz)
          exact ⟨v, hv ▸ hz, hv⟩
      have hcard : s.card = Q.card := by
        rw [← himg, Finset.card_image_of_injective _ (hinj a)]
      rw [← hcard]
      refine SimpleGraph.IsClique.card_le_cliqueNum (tc := ?_)
      intro u hu v hv huv
      simp only [Finset.coe_filter, hs, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      have hne : phi dom f a u ≠ phi dom f a v := fun h => huv (hinj a h)
      obtain ⟨a', ha'⟩ := adj_gen (hQ.isClique hu hv hne)
      have he := seed_eq (by omega) hf hne (mem_W_of_generates ha').1
        (mem_W_of_generates ha').2 (hQa hu) (hQa hv)
      subst he
      obtain ⟨u', v', huv', heq⟩ := ha'
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj a' h1, hinj a' h2]; exact huv'
      · rw [hinj a' h1, hinj a' h2]; exact huv'.symm
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    let a : A := Classical.arbitrary A
    rw [← Finset.card_image_of_injective s (hinj a)]
    refine SimpleGraph.IsClique.card_le_cliqueNum (tc := ?_)
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u ≠ v := fun h => hxy (h ▸ rfl)
    exact ⟨hxy, a, u, v, hs.isClique hu hv huv, rfl, rfl⟩
