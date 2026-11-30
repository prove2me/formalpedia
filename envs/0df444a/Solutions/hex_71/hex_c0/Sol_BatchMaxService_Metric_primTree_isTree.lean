-- Prove2me | solution 1 for BatchMaxService.Metric.primTree_isTree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:18:38.879221+00:00
-- url     : https://prove2.me/submissions/207eb031-1483-45a9-ba7f-456249c2053a

import Theorems.hex_fa.hex_24.Thm_BatchMaxService_Metric_parent_certificate_isTree
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal
open BatchMaxService.Metric
theorem G_cheapest_spec {n : ℕ} [MetricSpace (Fin n)] (es : List (Fin n × Fin n)) :
    (cheapest es = none → es = []) ∧ (∀ x, cheapest es = some x → x ∈ es) := by
  classical
  unfold cheapest
  generalize hg : (fun (best : Option (Fin n × Fin n)) (e : Fin n × Fin n) => match best with
    | none => some e
    | some b => if dist e.1 e.2 < dist b.1 b.2 then some e else some b) = g
  have key : ∀ (es : List (Fin n × Fin n)) (init : Option (Fin n × Fin n)),
      (es.foldl g init = none → init = none ∧ es = []) ∧
      (∀ x, es.foldl g init = some x → init = some x ∨ x ∈ es) := by
    intro es
    induction es with
    | nil => intro init; simp
    | cons e es ih =>
      intro init
      have hstep : g init e = some e ∨ ∃ b, init = some b ∧ g init e = some b := by
        subst hg
        cases init with
        | none => left; rfl
        | some b =>
          simp only
          split_ifs
          · left; rfl
          · right; exact ⟨b, rfl, rfl⟩
      obtain ⟨ih1, ih2⟩ := ih (g init e)
      refine ⟨fun h => ?_, fun x h => ?_⟩
      · rcases hstep with h' | ⟨b, -, h'⟩ <;>
          · simp only [List.foldl_cons] at h
            exact absurd (ih1 h).1 (by rw [h']; simp)
      · simp only [List.foldl_cons] at h
        rcases ih2 x h with h3 | h3
        · rcases hstep with h' | ⟨b, hb, h'⟩
          · rw [h'] at h3; right; simp [Option.some_inj.1 h3]
          · rw [h'] at h3; left; rw [hb, h3]
        · right; exact List.mem_cons_of_mem _ h3
  refine ⟨fun h => (key es none).1 h |>.2, fun x h => ?_⟩
  rcases (key es none).2 x h with h' | h'
  · simp at h'
  · exact h'
theorem G_primLoop {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n)) (r : Fin n) :
    ∀ (k : ℕ) (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) (rank : Fin n → ℕ)
      (par : Fin n → Fin n), r ∈ V → V ⊆ A →
      (∀ y ∈ V, y ≠ r → par y ∈ V ∧ rank (par y) < rank y ∧ s(par y, y) ∈ E) →
      (∀ e ∈ E, ∃ y ∈ V, y ≠ r ∧ e = s(par y, y)) →
      (A \ V).card ≤ k →
      IsTree (primLoop k A V E).1 ∧ (primLoop k A V E).1.vertices = A := by
  classical
  intro k
  induction k with
  | zero =>
    intro V E rank par hr hVA hpar hE hk
    have hVeq : V = A := by
      apply Finset.Subset.antisymm hVA
      intro x hx
      by_contra hxV
      have : x ∈ A \ V := Finset.mem_sdiff.2 ⟨hx, hxV⟩
      have := Finset.card_pos.2 ⟨x, this⟩
      omega
    subst hVeq
    rw [primLoop]
    exact ⟨parent_certificate_isTree V E r hr rank par hpar hE, rfl⟩
  | succ k ih =>
    intro V E rank par hr hVA hpar hE hk
    rw [primLoop]
    obtain ⟨hnone, hsome⟩ := G_cheapest_spec (crossing A V)
    split
    · rename_i hc
      have hcr := hnone hc
      have hVeq : V = A := by
        apply Finset.Subset.antisymm hVA
        intro x hx
        by_contra hxV
        have : (r, x) ∈ crossing A V := by
          unfold crossing
          refine List.mem_filter.2 ⟨?_, by simp [hr, hx, hxV]⟩
          unfold sitePairs
          simp
        rw [hcr] at this; simp at this
      subst hVeq
      exact ⟨parent_certificate_isTree V E r hr rank par hpar hE, rfl⟩
    · rename_i u v hc
      have hmem := hsome _ hc
      have hmem' : u ∈ V ∧ v ∈ A ∧ v ∉ V := by
        unfold crossing at hmem
        have := (List.mem_filter.1 hmem).2
        simpa using this
      obtain ⟨hu, hvA, hvV⟩ := hmem'
      set M := V.sup rank
      apply ih (insert v V) (insert s(u, v) E) (Function.update rank v (M + 1))
        (Function.update par v u) (Finset.mem_insert_of_mem hr)
        (Finset.insert_subset hvA hVA)
      · intro y hy hyr
        rcases Finset.mem_insert.1 hy with rfl | hyV
        · simp only [Function.update_self]
          have huy : u ≠ y := fun h => hvV (h ▸ hu)
          refine ⟨Finset.mem_insert_of_mem hu, ?_, Finset.mem_insert_self _ _⟩
          rw [Function.update_of_ne huy]
          exact Nat.lt_succ_of_le (Finset.le_sup hu)
        · have hyx : y ≠ v := fun h => hvV (h ▸ hyV)
          obtain ⟨hp, hrk, he⟩ := hpar y hyV hyr
          have hpx : par y ≠ v := fun h => hvV (h ▸ hp)
          simp only [Function.update_of_ne hyx, Function.update_of_ne hpx]
          exact ⟨Finset.mem_insert_of_mem hp, hrk, Finset.mem_insert_of_mem he⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | heE
        · refine ⟨v, Finset.mem_insert_self _ _, fun h => hvV (h ▸ hr), ?_⟩
          simp
        · obtain ⟨y, hyV, hyr, rfl⟩ := hE e heE
          have hyx : y ≠ v := fun h => hvV (h ▸ hyV)
          exact ⟨y, Finset.mem_insert_of_mem hyV, hyr, by simp [Function.update_of_ne hyx]⟩
      · have : A \ insert v V = (A \ V).erase v := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hvA, hvV⟩)]
        omega
theorem solution {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n)) (hA : A.Nonempty) :
    IsTree (primTree A).1 ∧ (primTree A).1.vertices = A := by
  classical
  unfold primTree
  split
  · rename_i h
    exfalso
    rw [List.head?_eq_none_iff] at h
    have : A.sort (· ≤ ·) ≠ [] := by
      intro h'
      have := congrArg List.length h'
      rw [Finset.length_sort] at this
      exact hA.card_pos.ne' this
    exact this h
  · rename_i r h
    have hr : r ∈ A := by
      have := List.mem_of_mem_head? h
      exact (Finset.mem_sort _).1 this
    simp only
    apply G_primLoop A r n {r} ∅ (fun _ => 0) id (Finset.mem_singleton_self r)
      (Finset.singleton_subset_iff.2 hr)
    · intro y hy hyr; exact absurd (Finset.mem_singleton.1 hy) hyr
    · intro e he; simp at he
    · calc (A \ {r}).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ Fintype.card (Fin n) := Finset.card_le_univ A
        _ = n := Fintype.card_fin n
