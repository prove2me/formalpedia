-- Prove2me | solution 1 for PopularMixed.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:33:54.117615+00:00
-- url     : https://prove2.me/submissions/17600d2c-df55-474f-8f1b-d72cfe8ee333

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_55.hex_ea.Def_PopularMixed_Double

open PopularMixed

private def topEdge {A B : Type*} [Fintype A] [Fintype B] (G : Instance A B) (a : A) (b : B) : Prop :=
  (a,b) ∈ G.E ∧ ∀ j, (a,j) ∈ G.E → G.rankA a b ≤ G.rankA a j

private theorem existsStable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) : ∃ S, G.IsStable S := by
  classical
  suffices aux : ∀ k (H : Instance A B), H.E.card = k → ∃ S, H.IsStable S from aux _ G rfl
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hk
    by_cases clash : ∃ a c b, topEdge H a b ∧ topEdge H c b ∧ H.rankB b c < H.rankB b a
    · obtain ⟨a,c,b,ha,hc,hbetter⟩ := clash
      let J : Instance A B := { H with
        E := H.E.erase (a,b)
        rankA_inj := fun u v w hv hw => H.rankA_inj u v w (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw)
        rankB_inj := fun u v w hv hw => H.rankB_inj u v w (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw) }
      have less : J.E.card < k := hk ▸ Finset.card_lt_card (Finset.erase_ssubset ha.1)
      obtain ⟨S,hm,hstable⟩ := ih _ less J rfl
      have sub : S ⊆ H.E := hm.1.trans (Finset.erase_subset ..)
      refine ⟨S,⟨sub,hm.2⟩,?_⟩
      rintro u v ⟨hu,huA,huB⟩
      by_cases eq : (u,v) = (a,b)
      · cases eq
        apply hstable c b
        refine ⟨Finset.mem_erase.mpr ⟨?_,hc.1⟩,?_,?_⟩
        · intro h; have heq := congrArg Prod.fst h; simp at heq; simpa [heq] using hbetter
        · intro j hj
          have hv := hc.2 j (sub hj)
          apply lt_of_le_of_ne hv
          intro same
          have hjv := H.rankA_inj c b j hc.1 (sub hj) same
          subst j; exact (huB _ hj).asymm hbetter
        · intro i hi; exact hbetter.trans (huB i hi)
      · exact hstable u v ⟨Finset.mem_erase.mpr ⟨eq,hu⟩,huA,huB⟩
    · let S := H.E.filter (fun p => topEdge H p.1 p.2)
      have mem a b : (a,b) ∈ S ↔ topEdge H a b := ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨h.1,h⟩⟩
      refine ⟨S,⟨Finset.filter_subset ..,?_,?_⟩,?_⟩
      · rintro ⟨a,b⟩ hi ⟨_,j⟩ hj rfl
        obtain ⟨hb,hb'⟩ := (mem _ _).mp hi
        obtain ⟨hj,hj'⟩ := (mem _ _).mp hj
        exact Prod.ext rfl (H.rankA_inj _ _ _ hb hj (le_antisymm (hb' _ hj) (hj' _ hb)))
      · rintro ⟨a,b⟩ hi ⟨c,_⟩ hj rfl
        have hu := (mem _ _).mp hi; have hv := (mem _ _).mp hj
        refine Prod.ext ?_ rfl
        apply H.rankB_inj _ _ _ hu.1 hv.1
        exact le_antisymm (le_of_not_gt (fun h => clash ⟨a,c,_,hu,hv,h⟩)) (le_of_not_gt (fun h => clash ⟨c,a,_,hv,hu,h⟩))
      · rintro a b ⟨hab,blocked,_⟩
        let s := Finset.univ.filter (fun j => (a,j) ∈ H.E)
        have hmem j : j ∈ s ↔ (a,j) ∈ H.E := by simp [s]
        obtain ⟨j,hj,hmin⟩ := s.exists_min_image (H.rankA a) ⟨b,(hmem b).mpr hab⟩
        have ht : topEdge H a j := ⟨(hmem _).mp hj,fun j' h => hmin j' ((hmem _).mpr h)⟩
        exact (ht.2 _ hab).not_gt (blocked j ((mem _ _).mpr ht))

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) :
    G.double.HasPerfectStableMatching := by
  classical
  obtain ⟨S,hm,stable⟩ := existsStable G
  let L : A ⊕ B → B ⊕ A → Prop
    | .inl a, .inl b => (a,b) ∈ S
    | .inr b, .inr a => (a,b) ∈ S
    | .inl a, .inr c => a = c ∧ ∀ b, (a,b) ∉ S
    | .inr b, .inl d => b = d ∧ ∀ a, (a,b) ∉ S
  let M := Finset.univ.filter (fun p : (A ⊕ B) × (B ⊕ A) => L p.1 p.2)
  have mem (u v) : (u,v) ∈ M ↔ L u v := by simp [M]
  have adj (u v) : (u,v) ∈ G.double.E ↔ G.dAdj u v := by simp [Instance.double]
  have sameA (a : A) (b d : B) (hb : (a,b) ∈ S) (hd : (a,d) ∈ S) : b = d := congrArg Prod.snd (hm.2.1 _ hb _ hd rfl)
  have sameB (b : B) (a c : A) (ha : (a,b) ∈ S) (hc : (c,b) ∈ S) : a = c := congrArg Prod.fst (hm.2.2 _ ha _ hc rfl)
  have matching : G.double.IsMatching M := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,v⟩ h; apply (adj _ _).mpr; have h' := (mem _ _).mp h
      cases u <;> cases v <;> simp only [L, Instance.dAdj] at * <;> first | exact hm.1 h' | exact h'.1
    · rintro ⟨u,v⟩ h ⟨_,w⟩ h' rfl
      have hv := (mem _ _).mp h; have hw := (mem _ _).mp h'
      refine Prod.ext rfl ?_; change v = w
      cases u <;> cases v <;> cases w <;> simp only [L,Sum.inl.injEq,Sum.inr.injEq] at hv hw ⊢ <;> grind
    · rintro ⟨u,v⟩ h ⟨w,_⟩ h' rfl
      have hu := (mem _ _).mp h; have hw := (mem _ _).mp h'
      refine Prod.ext ?_ rfl; change u = w
      cases u <;> cases v <;> cases w <;> simp only [L,Sum.inl.injEq,Sum.inr.injEq] at hu hw ⊢ <;> grind
  have perfA (a : A) : (∃ v, (Sum.inl a,v) ∈ M) ∧ ∃ u, (u,Sum.inr a) ∈ M := by
    by_cases ha : ∃ b, (a,b) ∈ S
    · obtain ⟨b,h⟩ := ha; exact ⟨⟨.inl b,(mem _ _).mpr h⟩,⟨.inr b,(mem _ _).mpr h⟩⟩
    · have no := not_exists.mp ha; exact ⟨⟨.inr a,(mem _ _).mpr ⟨rfl,no⟩⟩,⟨.inl a,(mem _ _).mpr ⟨rfl,no⟩⟩⟩
  have perfB (b : B) : (∃ v, (Sum.inr b,v) ∈ M) ∧ ∃ u, (u,Sum.inl b) ∈ M := by
    by_cases hb : ∃ a, (a,b) ∈ S
    · obtain ⟨a,h⟩ := hb; exact ⟨⟨.inr a,(mem _ _).mpr h⟩,⟨.inl a,(mem _ _).mpr h⟩⟩
    · have no := not_exists.mp hb; exact ⟨⟨.inl b,(mem _ _).mpr ⟨rfl,no⟩⟩,⟨.inr b,(mem _ _).mpr ⟨rfl,no⟩⟩⟩
  refine ⟨M,⟨matching,?_⟩, (fun | .inl a => (perfA a).1 | .inr b => (perfB b).1),
    (fun | .inl b => (perfB b).2 | .inr a => (perfA a).2)⟩
  rintro (a|b) (d|c) ⟨he,hu,hv⟩
  · exact stable a d ⟨(adj _ _).mp he,fun j hj => hu (.inl j) ((mem _ _).mpr hj),fun i hi => hv (.inl i) ((mem _ _).mpr hi)⟩
  · have eq : a = c := (adj _ _).mp he; subst c
    obtain ⟨v,h⟩ := (perfA a).1; have bad := hu v h
    cases v with
    | inl b => exact (G.rankA_lt_topA a b).asymm bad
    | inr i => exact (lt_irrefl _) bad
  · have eq : b = d := (adj _ _).mp he; subst d
    obtain ⟨v,h⟩ := (perfB b).1; have bad := hu v h
    cases v with
    | inr a => exact (G.rankB_lt_topB b a).asymm bad
    | inl j => exact (lt_irrefl _) bad
  · exact stable c b ⟨(adj _ _).mp he,fun j hj => hv (.inr j) ((mem _ _).mpr hj),fun i hi => hu (.inr i) ((mem _ _).mpr hi)⟩
