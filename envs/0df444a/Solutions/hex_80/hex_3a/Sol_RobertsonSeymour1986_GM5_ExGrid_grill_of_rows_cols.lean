-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.grill_of_rows_cols
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:41.596906+00:00
-- url     : https://prove2.me/submissions/d106152c-51e7-4072-b0e4-4c2b3568bb49

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace ExGrid_rowscols_aux
open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

theorem reach_chain {V : Type} (G : SimpleGraph V) (S : Set V) (cl : List V)
    (hc : List.IsChain G.Adj cl) (j : ℕ) : ∀ (i : ℕ) (hi : i < cl.length) (hji : j ≤ i)
    (hS : ∀ (k : ℕ) (hk : k < cl.length), j ≤ k → k ≤ i → cl[k] ∈ S),
    (G.induce S).Reachable ⟨cl[j], hS j (by omega) le_rfl hji⟩ ⟨cl[i], hS i hi hji le_rfl⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi hji hS
    have : j = 0 := by omega
    subst this
    rfl
  | succ i ih =>
    intro hi hji hS
    rcases Nat.eq_or_lt_of_le hji with h | h
    · subst h; rfl
    · have h1 := ih (by omega) (by omega) (fun k hk h1 h2 => hS k hk h1 (by omega))
      refine h1.trans (SimpleGraph.Adj.reachable ?_)
      exact List.isChain_iff_getElem.1 hc i hi

def row {V : Type} {N D : ℕ} (seg : Fin N → Fin D → List V) (s : Fin N) : List V :=
  (List.ofFn (seg s)).flatten

def Owns {V : Type} {N D : ℕ} (seg : Fin N → Fin D → List V) (col : Fin D → List V)
    (s : Fin N) (n : Fin D) (i : ℕ) : Prop :=
  ∃ j ≤ i, ∃ hj : j < (col n).length, (col n)[j] ∈ row seg s ∧
    ∀ (k : ℕ) (hk : k < (col n).length), j < k → k ≤ i → ∀ s', (col n)[k] ∉ row seg s'

def B {V : Type} {N D : ℕ} (seg : Fin N → Fin D → List V) (col : Fin D → List V)
    (a : Fin N × Fin D) : Set V :=
  {v | v ∈ seg a.1 a.2} ∪
    {v | ∃ (i : ℕ) (hi : i < (col a.2).length), (col a.2)[i] = v ∧ Owns seg col a.1 a.2 i}

theorem seg_sub_row {V : Type} {N D : ℕ} (seg : Fin N → Fin D → List V) (s : Fin N) (n : Fin D)
    (v : V) (hv : v ∈ seg s n) : v ∈ row seg s := by
  unfold row
  rw [List.mem_flatten]
  exact ⟨seg s n, by simp [List.mem_ofFn], hv⟩

theorem seg_disj {V : Type} {N D : ℕ} (seg : Fin N → Fin D → List V) (s : Fin N)
    (hnd : (row seg s).Nodup) (n n' : Fin D) (hne : n ≠ n') (v : V) (hv : v ∈ seg s n)
    (hv' : v ∈ seg s n') : False := by
  unfold row at hnd
  rw [List.nodup_flatten, List.pairwise_ofFn] at hnd
  rcases lt_or_gt_of_ne hne with h | h
  · exact hnd.2 h hv hv'
  · exact hnd.2 h hv' hv

theorem infix_two {α : Type} (L : List (List α)) (i : ℕ) (h : i + 1 < L.length) :
    L[i] ++ L[i + 1] <:+: L.flatten := by
  have h2 : [L[i], L[i + 1]] <:+: L := by
    refine ⟨L.take i, L.drop (i + 2), ?_⟩
    have e1 : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : L.drop (i + 1) = L[i + 1] :: L.drop (i + 2) := List.drop_eq_getElem_cons h
    conv_rhs => rw [← List.take_append_drop i L, e1, e2]
    simp
  have := h2.flatten
  simpa using this

section main
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N D : ℕ)
    (seg : Fin N → Fin D → List V) (col : Fin D → List V)
    (hrow : ∀ s, IsPathL G (List.ofFn (seg s)).flatten)
    (hseg : ∀ s n, seg s n ≠ [])
    (hrowdisj : ∀ s s', s ≠ s' → ∀ v ∈ (List.ofFn (seg s)).flatten,
      v ∉ (List.ofFn (seg s')).flatten)
    (hcol : ∀ n, IsPathL G (col n))
    (hcoldisj : ∀ n n', n ≠ n' → ∀ v ∈ col n, v ∉ col n')
    (honly : ∀ n s v, v ∈ col n → v ∈ (List.ofFn (seg s)).flatten → v ∈ seg s n)

include hrowdisj in
theorem owns_onrow (s : Fin N) (n : Fin D) (i : ℕ) (hi : i < (col n).length)
    (ho : Owns seg col s n i) (s' : Fin N) (hr : (col n)[i] ∈ row seg s') : s' = s := by
  obtain ⟨j, hji, hj, hjr, hoff⟩ := ho
  rcases Nat.eq_or_lt_of_le hji with h | h
  · subst h
    by_contra hne
    exact hrowdisj s' s hne _ hr hjr
  · exact absurd hr (hoff i hi h le_rfl s')

include hrowdisj in
theorem owns_unique (s s' : Fin N) (n : Fin D) (i : ℕ)
    (ho : Owns seg col s n i) (ho' : Owns seg col s' n i) : s = s' := by
  obtain ⟨j, hji, hj, hjr, hoff⟩ := ho
  obtain ⟨j', hji', hj', hjr', hoff'⟩ := ho'
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd hjr' (hoff j' hj' h hji' s')
  · subst h
    by_contra hne
    exact hrowdisj s s' hne _ hjr hjr'
  · exact absurd hjr (hoff' j hj h hji s)

include hrowdisj honly in
/-- Every element of a branch set is either in the segment, or an off-row vertex of the column. -/
theorem mem_B_cases (a : Fin N × Fin D) (v : V) (hv : v ∈ B seg col a) :
    v ∈ seg a.1 a.2 ∨ (v ∈ col a.2 ∧ (∀ s', v ∉ row seg s') ∧
      ∃ (i : ℕ) (hi : i < (col a.2).length), (col a.2)[i] = v ∧ Owns seg col a.1 a.2 i) := by
  rcases hv with hv | ⟨i, hi, rfl, ho⟩
  · exact Or.inl hv
  · by_cases hr : ∃ s', (col a.2)[i] ∈ row seg s'
    · obtain ⟨s', hs'⟩ := hr
      have := owns_onrow N D seg col hrowdisj a.1 a.2 i hi ho s' hs'
      rw [this] at hs'
      exact Or.inl (honly a.2 a.1 _ (List.getElem_mem _) hs')
    · push Not at hr
      exact Or.inr ⟨List.getElem_mem _, hr, i, hi, rfl, ho⟩

include hrow hrowdisj hcol hcoldisj honly in
theorem B_disj (a b : Fin N × Fin D) (hab : a ≠ b) : Disjoint (B seg col a) (B seg col b) := by
  rw [Set.disjoint_left]
  intro v hva hvb
  rcases mem_B_cases N D seg col hrowdisj honly a v hva with ha | ⟨ha1, ha2, i, hi, hia, hoa⟩ <;>
    rcases mem_B_cases N D seg col hrowdisj honly b v hvb with hb | ⟨hb1, hb2, i', hi', hib, hob⟩
  · by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      rw [← h1] at hb
      exact seg_disj seg a.1 (hrow a.1).2.1 a.2 b.2 h2 v ha hb
    · exact hrowdisj a.1 b.1 h1 v (seg_sub_row seg _ _ v ha) (seg_sub_row seg _ _ v hb)
  · exact hb2 a.1 (seg_sub_row seg _ _ v ha)
  · exact ha2 b.1 (seg_sub_row seg _ _ v hb)
  · by_cases h2 : a.2 = b.2
    · have h1 : a.1 ≠ b.1 := fun h1 => hab (Prod.ext h1 h2)
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h2 h1 hi hia hoa hi' hib hob
      subst h2
      have hii : i = i' := by
        rw [← hib] at hia
        exact ((hcol a2).2.1.getElem_inj_iff).1 hia
      subst hii
      exact h1 (owns_unique N D seg col hrowdisj a1 b1 a2 i hoa hob)
    · exact hcoldisj a.2 b.2 h2 v ha1 hb1


theorem owns_mem (a : Fin N × Fin D) (i : ℕ) (hi : i < (col a.2).length)
    (ho : Owns seg col a.1 a.2 i) : (col a.2)[i] ∈ B seg col a :=
  Set.mem_union_right _ ⟨i, hi, rfl, ho⟩

include hrow in
theorem seg_chain (s : Fin N) (n : Fin D) : List.IsChain G.Adj (seg s n) :=
  (hrow s).2.2.infix (List.infix_of_mem_flatten (by simp [List.mem_ofFn]))

include hrow hcol honly hseg in
theorem B_conn (a : Fin N × Fin D) : (G.induce (B seg col a)).Connected := by
  have hne := hseg a.1 a.2
  have h0 : 0 < (seg a.1 a.2).length := List.length_pos_of_ne_nil hne
  let x0 : B seg col a := ⟨(seg a.1 a.2)[0], Set.mem_union_left _ (List.getElem_mem _)⟩
  have kseg : ∀ (m : ℕ) (hm : m < (seg a.1 a.2).length),
      (G.induce (B seg col a)).Reachable x0
        ⟨(seg a.1 a.2)[m], Set.mem_union_left _ (List.getElem_mem _)⟩ := by
    intro m hm
    exact reach_chain G _ (seg a.1 a.2) (seg_chain G N D seg hrow a.1 a.2) 0 m hm
      (Nat.zero_le _) (fun k hk _ _ => Set.mem_union_left _ (List.getElem_mem _))
  have key : ∀ u : B seg col a, (G.induce (B seg col a)).Reachable x0 u := by
    rintro ⟨u, hu⟩
    simp only [B, Set.mem_union, Set.mem_ofPred_eq] at hu
    rcases hu with hu | ⟨i, hi, rfl, ho⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hu
      exact kseg m hm
    · obtain ⟨j, hji, hj, hjr, hoff⟩ := ho
      have hjs : (col a.2)[j] ∈ seg a.1 a.2 := honly a.2 a.1 _ (List.getElem_mem _) hjr
      obtain ⟨m, hm, hmj⟩ := List.mem_iff_getElem.1 hjs
      have hS : ∀ (k : ℕ) (hk : k < (col a.2).length), j ≤ k → k ≤ i →
          (col a.2)[k] ∈ B seg col a := fun k hk h1 h2 =>
        owns_mem N D seg col a k hk ⟨j, h1, hj, hjr, fun k' hk' h3 h4 => hoff k' hk' h3 (le_trans h4 h2)⟩
      have r1 := reach_chain G _ (col a.2) (hcol a.2).2.2 j i hi hji hS
      have r0 := kseg m hm
      refine r0.trans ?_
      convert r1 using 2
      exact Subtype.ext hmj
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (key u).symm.trans (key v), ⟨x0⟩⟩

def Γ : SimpleGraph (Fin N × Fin D) :=
  SimpleGraph.fromRel (fun a b => ∃ x ∈ B seg col a, ∃ y ∈ B seg col b, G.Adj x y)

include hrow hseg in
theorem row_adj (s : Fin N) (n n' : Fin D) (h : n.val + 1 = n'.val) :
    (Γ G N D seg col).Adj (s, n) (s, n') := by
  rw [Γ, SimpleGraph.fromRel_adj]
  refine ⟨fun e => by
    have := congrArg (fun p : Fin N × Fin D => p.2.val) e
    simp only at this
    omega, Or.inl ?_⟩
  have hl : n.val + 1 < (List.ofFn (seg s)).length := by simp; omega
  have hinf := infix_two (List.ofFn (seg s)) n.val hl
  have hc := ((hrow s).2.2).infix hinf
  have e1 : (List.ofFn (seg s))[n.val] = seg s n := by rw [List.getElem_ofFn]
  have e2 : (List.ofFn (seg s))[n.val + 1] = seg s n' := by
    rw [List.getElem_ofFn]; exact congrArg (seg s) (Fin.ext h)
  rw [e1, e2] at hc
  exact ⟨_, Set.mem_union_left _ (List.getLast_mem (hseg s n)), _,
    Set.mem_union_left _ (List.head_mem (hseg s n')),
    hc.rel_getLast_head_of_append (hseg s n) (hseg s n')⟩

include hcol in
theorem col_forward (n : Fin D) (s : Fin N) (i : ℕ) (ho : Owns seg col s n i) :
    ∀ i', i ≤ i' → ∀ (hi' : i' < (col n).length), ∃ s', Owns seg col s' n i' ∧
      ((Γ G N D seg col).comap (fun t : Fin N => (t, n))).Reachable s s' := by
  intro i'
  induction i' with
  | zero =>
    intro hii' hi'
    have : i = 0 := by omega
    subst this
    exact ⟨s, ho, SimpleGraph.Reachable.refl _⟩
  | succ i' ih =>
    intro hii' hi'
    rcases Nat.eq_or_lt_of_le hii' with h | h
    · subst h; exact ⟨s, ho, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨s'', ho'', hr⟩ := ih (by omega) (by omega)
      by_cases hrow' : ∃ t, (col n)[i' + 1] ∈ row seg t
      · obtain ⟨t, ht⟩ := hrow'
        have hot : Owns seg col t n (i' + 1) :=
          ⟨i' + 1, le_rfl, hi', ht, fun k hk h1 h2 => absurd h2 (by omega)⟩
        refine ⟨t, hot, hr.trans ?_⟩
        by_cases hst : s'' = t
        · subst hst; exact SimpleGraph.Reachable.refl _
        · apply SimpleGraph.Adj.reachable
          rw [SimpleGraph.comap_adj, Γ, SimpleGraph.fromRel_adj]
          refine ⟨fun e => hst (congrArg Prod.fst e), Or.inl ⟨(col n)[i'],
            owns_mem N D seg col (s'', n) i' (show i' < (col n).length by omega) ho'', (col n)[i' + 1],
            owns_mem N D seg col (t, n) (i' + 1) hi' hot,
            List.isChain_iff_getElem.1 (hcol n).2.2 i' hi'⟩⟩
      · push Not at hrow'
        obtain ⟨j, hji, hj, hjr, hoff⟩ := ho''
        refine ⟨s'', ⟨j, by omega, hj, hjr, fun k hk h1 h2 => ?_⟩, hr⟩
        rcases Nat.lt_or_ge k (i' + 1) with h3 | h3
        · exact hoff k hk h1 (by omega)
        · have : k = i' + 1 := by omega
          subst this
          exact hrow'

include hcol hrowdisj in
theorem col_conn (hN : 0 < N) (hmeet : ∀ n s, ∃ v ∈ col n, v ∈ seg s n) (n : Fin D) :
    ((Γ G N D seg col).comap (fun t : Fin N => (t, n))).Connected := by
  have hown : ∀ s, ∃ i, ∃ hi : i < (col n).length, Owns seg col s n i := by
    intro s
    obtain ⟨v, hv1, hv2⟩ := hmeet n s
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv1
    exact ⟨i, hi, i, le_rfl, hi, seg_sub_row seg s n _ hv2, fun k hk h1 h2 => absurd h2 (by omega)⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun s s' => ?_, ⟨⟨0, hN⟩⟩⟩
  obtain ⟨i, hi, ho⟩ := hown s
  obtain ⟨i', hi', ho'⟩ := hown s'
  rcases le_total i i' with h | h
  · obtain ⟨t, hot, hr⟩ := col_forward G N D seg col hcol n s i ho i' h hi'
    rw [owns_unique N D seg col hrowdisj t s' n i' hot ho'] at hr
    exact hr
  · obtain ⟨t, hot, hr⟩ := col_forward G N D seg col hcol n s' i' ho' i h hi
    rw [owns_unique N D seg col hrowdisj t s n i hot ho] at hr
    exact hr.symm

end main

end ExGrid_rowscols_aux

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid ExGrid_rowscols_aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N D : ℕ)
    (hN : 0 < N) (seg : Fin N → Fin D → List V) (col : Fin D → List V)
    (hrow : ∀ s, IsPathL G (List.ofFn (seg s)).flatten)
    (hseg : ∀ s n, seg s n ≠ [])
    (hrowdisj : ∀ s s', s ≠ s' → ∀ v ∈ (List.ofFn (seg s)).flatten,
      v ∉ (List.ofFn (seg s')).flatten)
    (hcol : ∀ n, IsPathL G (col n))
    (hcoldisj : ∀ n n', n ≠ n' → ∀ v ∈ col n, v ∉ col n')
    (hmeet : ∀ n s, ∃ v ∈ col n, v ∈ seg s n)
    (honly : ∀ n s v, v ∈ col n → v ∈ (List.ofFn (seg s)).flatten → v ∈ seg s n) :
    ∃ Γ : SimpleGraph (Fin N × Fin D), IsGrill Γ ∧ IsMinor Γ G := by
  refine ⟨ExGrid_rowscols_aux.Γ G N D seg col,
    ⟨fun s n n' h => row_adj G N D seg col hrow hseg s n n' h,
     fun n => col_conn G N D seg col hrowdisj hcol hN hmeet n⟩, ?_⟩
  refine ⟨B seg col, fun a => ⟨⟨_, Set.mem_union_left _ (List.head_mem (hseg a.1 a.2))⟩,
    B_conn G N D seg col hrow hseg hcol honly a⟩,
    fun a b hab => B_disj G N D seg col hrow hrowdisj hcol hcoldisj honly a b hab, ?_⟩
  intro a b hab
  rw [ExGrid_rowscols_aux.Γ, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with ⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩
  · exact ⟨x, hx, y, hy, hxy⟩
  · exact ⟨y, hy, x, hx, hxy.symm⟩
