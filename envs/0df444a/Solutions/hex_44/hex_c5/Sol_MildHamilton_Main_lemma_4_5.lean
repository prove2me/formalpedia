-- Prove2me | solution 1 for MildHamilton.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:17.98246+00:00
-- url     : https://prove2.me/submissions/54a9d3a7-7714-48a5-af35-97bf4b5f5a28

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router
import Theorems.hex_98.hex_0a.Thm_MildHamilton_Main_comparator_of_cycle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MildHamilton.Main

namespace MHx_CMP45

theorem finRotate_val {k : ℕ} [NeZero k] (x : Fin k) : (finRotate k x).val = (x.val + 1) % k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  rw [finRotate_succ_apply, Fin.val_add]
  rcases m with _ | m
  · simp
  · simp

theorem cycleAdj_cases {k : ℕ} [NeZero k] {x y : Fin k} (h : cycleAdj x y) :
    y = finRotate k x ∨ y = (finRotate k).symm x := by
  rcases h with h | h
  · left; apply Fin.ext; rw [finRotate_val]; exact h.symm
  · right; rw [Equiv.eq_symm_apply]; apply Fin.ext; rw [finRotate_val]; exact h

theorem cycleAdj_irrefl {k : ℕ} (hk : 2 ≤ k) (x : Fin k) : ¬ cycleAdj x x := by
  have hx := x.2
  intro h
  have h' : (x.val + 1) % k = x.val := by rcases h with h | h <;> exact h
  by_cases hlt : x.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at h'; omega
  · have : x.val + 1 = k := by omega
    rw [this, Nat.mod_self] at h'; omega

section lists
variable {α : Type*}

theorem mem_zip_tail {l : List α} {u w : α} :
    (u, w) ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = u ∧ l[i + 1] = w := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.getElem_zip] at he
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_, ?_⟩
    · have := congrArg Prod.fst he; simpa using this
    · have := congrArg Prod.snd he; simpa [List.getElem_tail] using this
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by simp; omega, ?_⟩
    rw [List.getElem_zip]
    simp [List.getElem_tail, h1, h2]

theorem chain_listEdge (l : List α) : l.IsChain (IsListEdge l) := by
  rw [List.isChain_iff_getElem]
  intro i h
  exact Or.inl (mem_zip_tail.mpr ⟨i, h, rfl, rfl⟩)

theorem listEdge_idx {l : List α} {u w : α} (h : IsListEdge l u w) :
    ∃ i, ∃ h : i + 1 < l.length, (l[i] = u ∧ l[i + 1] = w) ∨ (l[i] = w ∧ l[i + 1] = u) := by
  rcases h with h | h
  · obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail.mp h
    exact ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail.mp h
    exact ⟨i, hi, Or.inr ⟨h1, h2⟩⟩

theorem listEdge_mem {l : List α} {u w : α} (h : IsListEdge l u w) : u ∈ l ∧ w ∈ l := by
  obtain ⟨i, hi, h | h⟩ := listEdge_idx h
  · exact ⟨h.1 ▸ List.getElem_mem _, h.2 ▸ List.getElem_mem _⟩
  · exact ⟨h.2 ▸ List.getElem_mem _, h.1 ▸ List.getElem_mem _⟩

variable [DecidableEq α]

theorem listEdge_ne {l : List α} (hl : l.Nodup) {u w : α} (h : IsListEdge l u w) : u ≠ w := by
  obtain ⟨i, hi, h | h⟩ := listEdge_idx h
  · intro e
    have := (List.Nodup.getElem_inj_iff hl).mp (h.1.trans (e.trans h.2.symm))
    omega
  · intro e
    have := (List.Nodup.getElem_inj_iff hl).mp (h.1.trans (e.symm.trans h.2.symm))
    omega

theorem listEdge_cand {l : List α} (hl : l.Nodup) {u w : α} (h : IsListEdge l u w) :
    w = l.getD (l.idxOf u + 1) u ∨ w = l.getD (l.idxOf u - 1) u := by
  obtain ⟨i, hi, h | h⟩ := listEdge_idx h
  · have hu : l.idxOf u = i := by rw [← h.1]; exact hl.idxOf_getElem i (by omega)
    left; rw [hu, List.getD_eq_getElem _ _ hi, h.2]
  · have hu : l.idxOf u = i + 1 := by rw [← h.2]; exact hl.idxOf_getElem (i + 1) hi
    right; rw [hu, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega), h.1]

theorem cand_end {l : List α} (hl : l.Nodup) {u : α} (h : l.head? = some u ∨ l.getLast? = some u) :
    l.getD (l.idxOf u + 1) u = u ∨ l.getD (l.idxOf u - 1) u = u := by
  rcases h with h | h
  · match l, h with
    | a :: t, h =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      right; simp
  · have hne : l ≠ [] := by rintro rfl; simp at h
    have hlen : 0 < l.length := List.length_pos_iff.mpr hne
    have hu : l[l.length - 1] = u := by
      rw [List.getLast?_eq_getElem?] at h
      rw [List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have hidx : l.idxOf u = l.length - 1 := by
      rw [← hu]; exact hl.idxOf_getElem _ (by omega)
    left; rw [hidx, List.getD_eq_default _ _ (by omega)]

end lists

theorem rpath_decomp {V : Type*} {r : V → V → Prop} {u v : V} {l : List V} (h : IsRPath r u v l)
    (huv : u ≠ v) : l = u :: (MildHamilton.Main.interior l ++ [v]) := by
  obtain ⟨_, _, hh, hl⟩ := h
  match l, hh with
  | u' :: t, hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have ht : t ≠ [] := by
      rintro rfl
      simp at hl
      exact huv hl
    have hl' : t.getLast? = some v := by
      cases t with
      | nil => exact absurd rfl ht
      | cons a t' => rw [List.getLast?_cons_cons] at hl; exact hl
    simp only [MildHamilton.Main.interior, List.tail_cons, List.cons.injEq, true_and]
    exact (List.dropLast_append_getLast? v (by simp [hl'])).symm

theorem pairing_unique {k : ℕ} {A B : Finset (Fin k)} {P : Finset (Fin k × Fin k)}
    (hp : IsCyclePairing A B P) {e e' : Fin k × Fin k} (he : e ∈ P) (he' : e' ∈ P) {x : Fin k}
    (h : e.1 = x ∨ e.2 = x) (h' : e'.1 = x ∨ e'.2 = x) : e = e' := by
  obtain ⟨_, h1A, h1B, h2A, h2B⟩ := hp.1 e he
  have hA : x ∉ A := by rcases h with rfl | rfl <;> assumption
  have hB : x ∉ B := by rcases h with rfl | rfl <;> assumption
  exact (hp.2 x hA hB).unique ⟨he, h⟩ ⟨he', h'⟩

/-! ## Existence of the subdivided graph -/

section constr
variable {k : ℕ} (P : Finset (Fin k × Fin k)) (L : Fin k × Fin k → ℕ)

abbrev VV := Fin k ⊕ (Σ e : P, Fin (L e.1 - 1))

def QQ (e : Fin k × Fin k) : List (VV P L) :=
  if he : e ∈ P then
    Sum.inl e.1 :: (List.ofFn (fun i : Fin (L e - 1) => (Sum.inr ⟨⟨e, he⟩, i⟩ : VV P L)) ++
      [Sum.inl e.2])
  else []

def RR (u w : VV P L) : Prop :=
  (∃ x y, cycleAdj x y ∧ u = Sum.inl x ∧ w = Sum.inl y) ∨ ∃ e ∈ P, IsListEdge (QQ P L e) u w

theorem mem_QQ {e : Fin k × Fin k} (he : e ∈ P) {v : VV P L} :
    v ∈ QQ P L e ↔ v = Sum.inl e.1 ∨ v = Sum.inl e.2 ∨ ∃ i, v = Sum.inr ⟨⟨e, he⟩, i⟩ := by
  simp only [QQ, he, dif_pos, List.mem_cons, List.mem_append, List.mem_ofFn,
    List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨i, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)

theorem QQ_nodup {e : Fin k × Fin k} (he : e ∈ P) (hne : e.1 ≠ e.2) : (QQ P L e).Nodup := by
  simp only [QQ, he, dif_pos]
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, List.nodup_singleton _, ?_⟩
  · simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩; cases hi
    · intro h; exact hne (Sum.inl_injective h)
  · refine List.nodup_ofFn_ofInjective ?_
    intro i j hij
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hij
    exact hij
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_ofFn, List.mem_singleton] at ha hb
    obtain ⟨i, rfl⟩ := ha
    cases hb

theorem RR_symm (u w : VV P L) : RR P L u w → RR P L w u := by
  rintro (⟨x, y, h, rfl, rfl⟩ | ⟨e, he, h⟩)
  · exact Or.inl ⟨y, x, Or.symm h, rfl, rfl⟩
  · exact Or.inr ⟨e, he, Or.symm h⟩

theorem RR_irrefl (hk : 2 ≤ k) (hP : ∀ e ∈ P, e.1 ≠ e.2) (u : VV P L) : ¬ RR P L u u := by
  rintro (⟨x, y, h, rfl, hy⟩ | ⟨e, he, h⟩)
  · cases Sum.inl_injective hy
    exact cycleAdj_irrefl hk x h
  · exact listEdge_ne (QQ_nodup P L he (hP e he)) h rfl

def SS : SimpleGraph (VV P L) := SimpleGraph.fromRel (RR P L)

theorem SS_adj (hk : 2 ≤ k) (hP : ∀ e ∈ P, e.1 ≠ e.2) (u w : VV P L) :
    (SS P L).Adj u w ↔ RR P L u w := by
  rw [SS, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact RR_symm P L _ _ h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact RR_irrefl P L hk hP u h

theorem subdivided_exists {A B : Finset (Fin k)} (hp : IsCyclePairing A B P) (hk : 2 ≤ k)
    (hL : ∀ e ∈ P, 1 ≤ L e) :
    IsSubdividedCycle P (SS P L) Sum.inl (QQ P L) ∧ ∀ e ∈ P, (QQ P L e).length = L e + 1 := by
  have hP : ∀ e ∈ P, e.1 ≠ e.2 := fun e he => (hp.1 e he).1
  refine ⟨⟨Sum.inl_injective, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    refine ⟨(chain_listEdge _).imp (fun u w h => (SS_adj P L hk hP u w).mpr
      (Or.inr ⟨e, he, h⟩)), QQ_nodup P L he (hP e he), ?_, ?_⟩
    · simp [QQ, he]
    · simp only [QQ, he, dif_pos]
      have : ∀ (a b : VV P L) (m : List (VV P L)), (a :: (m ++ [b])).getLast? = some b := by
        intro a b m; rw [← List.cons_append, List.getLast?_concat]
      exact this _ _ _
  · intro e he x hx
    simp only [QQ, he, dif_pos, MildHamilton.Main.interior, List.tail_cons] at hx
    rw [List.dropLast_concat] at hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rintro ⟨y, hy⟩
    cases hy
  · intro e he e' he' hne a ha hb
    rw [mem_QQ P L he] at ha
    rw [mem_QQ P L he'] at hb
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · rcases hb with h | h | ⟨j, h⟩
      · exact hne (pairing_unique hp he he' (Or.inl rfl) (Or.inl (Sum.inl_injective h).symm))
      · exact hne (pairing_unique hp he he' (Or.inl rfl) (Or.inr (Sum.inl_injective h).symm))
      · cases h
    · rcases hb with h | h | ⟨j, h⟩
      · exact hne (pairing_unique hp he he' (Or.inr rfl) (Or.inl (Sum.inl_injective h).symm))
      · exact hne (pairing_unique hp he he' (Or.inr rfl) (Or.inr (Sum.inl_injective h).symm))
      · cases h
    · rcases hb with h | h | ⟨j, h⟩
      · cases h
      · cases h
      · simp only [Sum.inr.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
        exact hne h.1
  · intro u
    rcases u with x | ⟨⟨e, he⟩, i⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨e, he, (mem_QQ P L he).mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩
  · intro u w
    exact SS_adj P L hk hP u w
  · intro e he
    simp [QQ, he]
    have := hL e he
    omega

end constr

/-! ## Degree bound -/

open Classical in
theorem maxDegree_le {k : ℕ} [NeZero k] {A B : Finset (Fin k)} {P : Finset (Fin k × Fin k)}
    (hp : IsCyclePairing A B P) (V : Type) [Fintype V] (S : SimpleGraph V) (c : Fin k → V)
    (Q : Fin k × Fin k → List V) (hS : IsSubdividedCycle P S c Q) : S.maxDegree ≤ 3 := by
  have hP : ∀ e ∈ P, e.1 ≠ e.2 := fun e he => (hp.1 e he).1
  have hdec : ∀ e ∈ P, Q e = c e.1 :: (MildHamilton.Main.interior (Q e) ++ [c e.2]) :=
    fun e he => rpath_decomp (hS.path e he) (fun h => hP e he (hS.c_injective h))
  -- a cycle vertex on a path is one of its ends
  have hend : ∀ e ∈ P, ∀ x, c x ∈ Q e → e.1 = x ∨ e.2 = x := by
    intro e he x hx
    rw [hdec e he] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · exact Or.inl (hS.c_injective h).symm
    · exact absurd ⟨x, rfl⟩ (hS.interior_off_cycle e he _ h)
    · exact Or.inr (hS.c_injective h).symm
  have hcard3 : ∀ (s : Finset V) (v : V), v ∈ s → s.card ≤ 4 → (s.erase v).card ≤ 3 := by
    intro s v hv hs
    rw [Finset.card_erase_of_mem hv]; omega
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v ∈ Set.range c
  · obtain ⟨x, rfl⟩ := hv
    by_cases hx : ∃ e ∈ P, e.1 = x ∨ e.2 = x
    · obtain ⟨e0, he0, hx0⟩ := hx
      set l := Q e0
      have hl : l.Nodup := (hS.path e0 he0).2.1
      have hc := cand_end hl (u := c x) (by
        rcases hx0 with rfl | rfl
        · exact Or.inl (hS.path e0 he0).2.2.1
        · exact Or.inr (hS.path e0 he0).2.2.2)
      let T : Finset V := {c (finRotate k x), c ((finRotate k).symm x),
        l.getD (l.idxOf (c x) + 1) (c x), l.getD (l.idxOf (c x) - 1) (c x)}
      have hsub : S.neighborFinset (c x) ⊆ T.erase (c x) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_erase]
        refine ⟨(S.ne_of_adj hw).symm, ?_⟩
        rcases (hS.adj_iff _ _).mp hw with ⟨x', y, hxy, hx', rfl⟩ | ⟨e, he, h⟩
        · cases hS.c_injective hx'
          rcases cycleAdj_cases hxy with rfl | rfl <;> simp [T]
        · have he' : e = e0 := pairing_unique hp he he0 (hend e he x (listEdge_mem h).1) hx0
          subst he'
          rcases listEdge_cand hl h with h' | h' <;> rw [h'] <;> simp [T]
      have hmem : c x ∈ T := by
        rcases hc with h | h
        · rw [← h]; simp [T]
        · rw [← h]; simp [T]
      exact (Finset.card_le_card hsub).trans (hcard3 T _ hmem Finset.card_le_four)
    · have hsub : S.neighborFinset (c x) ⊆ {c (finRotate k x), c ((finRotate k).symm x)} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases (hS.adj_iff _ _).mp hw with ⟨x', y, hxy, hx', rfl⟩ | ⟨e, he, h⟩
        · cases hS.c_injective hx'
          rcases cycleAdj_cases hxy with rfl | rfl <;> simp
        · exact absurd ⟨e, he, hend e he x (listEdge_mem h).1⟩ hx
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by norm_num))
  · obtain ⟨e0, he0, hv0⟩ := (hS.spanning v).resolve_left hv
    set l := Q e0
    have hl : l.Nodup := (hS.path e0 he0).2.1
    have hsub : S.neighborFinset v ⊆ {l.getD (l.idxOf v + 1) v, l.getD (l.idxOf v - 1) v} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases (hS.adj_iff _ _).mp hw with ⟨x', y, _, hx', _⟩ | ⟨e, he, h⟩
      · exact absurd ⟨x', hx'.symm⟩ hv
      · have he' : e = e0 := by
          by_contra hne
          exact hS.paths_disjoint e he e0 he0 hne (listEdge_mem h).1 hv0
        subst he'
        rcases listEdge_cand hl h with h' | h' <;> rw [h'] <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by norm_num))

end MHx_CMP45

open Classical in
theorem solution (k : ℕ) [NeZero k] (hk : Even k) (h4 : 4 ≤ k) :
    ∃ (A B : Finset (Fin k)) (P : Finset (Fin k × Fin k)),
      Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧ IsCyclePairing A B P ∧
      (∀ L : Fin k × Fin k → ℕ, (∀ e ∈ P, 1 ≤ L e) →
        ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (c : Fin k → V)
          (Q : Fin k × Fin k → List V),
          IsSubdividedCycle P S c Q ∧ ∀ e ∈ P, (Q e).length = L e + 1) ∧
      ∀ (V : Type) [Fintype V] (S : SimpleGraph V) (c : Fin k → V)
        (Q : Fin k × Fin k → List V), IsSubdividedCycle P S c Q →
        IsComparator S.Adj Finset.univ (A.image c) (B.image c) ∧ S.maxDegree ≤ 3 := by
  obtain ⟨P, a1, a2, b1, b2, h12, h11, h1b2, h21, h22, hb, hp, hcomp⟩ :=
    MildHamilton.Main.comparator_of_cycle k hk h4
  refine ⟨{a1, a2}, {b1, b2}, P, ?_, Finset.card_pair h12, Finset.card_pair hb, hp, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> simp_all
  · intro L hL
    obtain ⟨h1, h2⟩ := MHx_CMP45.subdivided_exists P L hp (by omega) hL
    exact ⟨_, inferInstance, _, _, _, h1, h2⟩
  · intro V _ S c Q hS
    refine ⟨?_, MHx_CMP45.maxDegree_le hp V S c Q hS⟩
    have hint : ∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∈ Q e := fun e _ x hx =>
      ((List.dropLast_sublist _).trans (List.tail_sublist _)).subset hx
    have H := hcomp (V := V) S.Adj (fun x y h => h.symm) c hS.c_injective
      (fun i => (hS.adj_iff _ _).mpr (Or.inl ⟨i, finRotate k i,
        Or.inl (MHx_CMP45.finRotate_val i).symm, rfl, rfl⟩))
      Q hS.path hS.interior_off_cycle
      (fun e he e' he' hne a ha hb => hS.paths_disjoint e he e' he' hne (hint e he a ha)
        (hint e' he' a hb))
    have hW : (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, List.mem_toFinset, iff_true]
      rcases hS.spanning u with ⟨x, hx⟩ | h
      · exact Or.inl ⟨x, hx⟩
      · exact Or.inr h
    rw [hW] at H
    simpa [Finset.image_insert, Finset.image_singleton] using H
