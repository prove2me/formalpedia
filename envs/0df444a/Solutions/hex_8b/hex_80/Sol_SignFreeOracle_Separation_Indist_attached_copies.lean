-- Prove2me | solution 1 for SignFreeOracle.Separation.Indist.attached_copies
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:58.971956+00:00
-- url     : https://prove2.me/submissions/f795bc9a-e8d9-49b0-a0d5-057a05bd7529

import Definitions.hex_74.hex_66.Def_SignFreeOracle_Separation_Attachment
import Theorems.hex_f6.hex_9a.Thm_SignFreeOracle_Separation_lemma_3_9

set_option autoImplicit false

namespace SignFreeOracle.Separation.LocalExpl
open SignFreeOracle.Separation
def WF (t : TreeShape) : Prop := 1 ≤ t.size ∧ ∀ e ∈ t.edges, e.1 < t.size ∧ e.2 < t.size
theorem pc_bound : ∀ (ts : List TreeShape) (offset : ℕ), 1 ≤ offset → (∀ t ∈ ts, WF t) →
    ∀ e ∈ (placeChildren offset ts).1, e.1 < offset + (ts.map TreeShape.size).sum ∧
      e.2 < offset + (ts.map TreeShape.size).sum
  | [], _, _, _ => by simp [placeChildren]
  | t :: ts, offset, hoff, hwf => by
    intro e he
    have ht := hwf t (by simp)
    have ih := pc_bound ts (offset + t.size) (by omega) (fun t' h' => hwf t' (by simp [h']))
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    simp only [List.map_cons, List.sum_cons]
    have hts := ht.1
    rcases he with rfl | ⟨e', he', rfl⟩ | he
    · simp only; constructor <;> omega
    · have := ht.2 e' he'
      simp only; constructor <;> omega
    · have := ih e he
      constructor <;> omega
theorem treeNode_wf (m : Bool) (cs : List TreeShape) (h : ∀ t ∈ cs, WF t) : WF (treeNode m cs) := by
  refine ⟨by simp [treeNode], ?_⟩
  intro e he
  have := pc_bound cs 1 le_rfl h e he
  simpa [treeNode] using this
theorem treeNode_size (m : Bool) (cs : List TreeShape) :
    (treeNode m cs).size = 1 + (cs.map TreeShape.size).sum := rfl
theorem pd_wf (b : ℕ) (atts : List TreeShape) (h : ∀ t ∈ atts, WF t) :
    ∀ D, WF (perfectDecorated b atts D)
  | 0 => treeNode_wf true [] (by simp)
  | D + 1 => by
    unfold perfectDecorated
    apply treeNode_wf
    intro t ht
    rcases List.mem_append.mp ht with h1 | h1
    · rw [List.eq_of_mem_replicate h1]; exact pd_wf b atts h D
    · exact h t h1
theorem pd_size (b : ℕ) (atts : List TreeShape) :
    ∀ D, (perfectDecorated b atts D).size ≤ (b + 1) ^ D * (1 + (atts.map TreeShape.size).sum)
  | 0 => by
    unfold perfectDecorated; rw [treeNode_size]; simp
  | D + 1 => by
    unfold perfectDecorated
    rw [treeNode_size]
    have ih := pd_size b atts D
    simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    set s := (atts.map TreeShape.size).sum
    have h1 : 1 ≤ (b + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    calc 1 + (b * (perfectDecorated b atts D).size + s)
        ≤ 1 + (b * ((b + 1) ^ D * (1 + s)) + s) := by gcongr
      _ = (1 + s) + b * ((b + 1) ^ D * (1 + s)) := by ring
      _ ≤ (b + 1) ^ D * (1 + s) + b * ((b + 1) ^ D * (1 + s)) := by
          gcongr; exact Nat.le_mul_of_pos_left _ h1
      _ = (b + 1) ^ (D + 1) * (1 + s) := by ring
theorem treeList_wf (n : ℕ) : ∀ k, ∀ t ∈ treeList n k, WF t
  | 0 => by simp [treeList]
  | k + 1 => by
    intro t ht
    simp only [treeList, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact treeList_wf n k t ht
    · apply pd_wf
      intro t' ht'
      simp only [List.mem_flatMap, List.mem_replicate] at ht'
      obtain ⟨t0, ht0, _, rfl⟩ := ht'
      exact treeList_wf n k t0 ht0
theorem treeList_sum_succ (n k : ℕ) :
    ((treeList n (k + 1)).map TreeShape.size).sum = ((treeList n k).map TreeShape.size).sum +
      (perfectDecorated (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate (Nat.sqrt n) {t with marked := []}) (depth n (k + 1))).size := by
  simp [treeList]
theorem flatMap_rep_sum (s : ℕ) (l : List TreeShape) :
    ((l.flatMap fun t => List.replicate s {t with marked := []}).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
    ring
theorem flatMap_rep_sum' (s : ℕ) (l : List TreeShape) :
    ((l.flatMap fun t => List.replicate s t).map TreeShape.size).sum =
      s * (l.map TreeShape.size).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
    ring
theorem treeList_size_bound (n Dm : ℕ) (hn : Nat.sqrt n + 1 ≤ 2 * n)
    (hD : ∀ j, 1 ≤ j → j ≤ Nat.sqrt n → depth n j ≤ Dm) :
    ∀ k, k ≤ Nat.sqrt n →
      1 + Nat.sqrt n * ((treeList n k).map TreeShape.size).sum ≤ (2 * n) ^ (k * (Dm + 1))
  | 0, _ => by simp [treeList]
  | k + 1, hk => by
    have ih := treeList_size_bound n Dm hn hD k (by omega)
    rw [treeList_sum_succ]
    set s := Nat.sqrt n
    set Z := ((treeList n k).map TreeShape.size).sum
    have hp := pd_size (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate s {t with marked := []}) (depth n (k + 1))
    rw [flatMap_rep_sum] at hp
    have hdeg : degree n (k + 1) - 1 + 1 ≤ 2 * n := by unfold degree; omega
    have hX : 1 ≤ 2 * n := by omega
    have hdep : depth n (k + 1) ≤ Dm := hD (k + 1) (by omega) hk
    have h2 : (degree n (k + 1) - 1 + 1) ^ depth n (k + 1) ≤ (2 * n) ^ Dm :=
      (Nat.pow_le_pow_left hdeg _).trans (Nat.pow_le_pow_right hX hdep)
    set P := (perfectDecorated (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate s {t with marked := []}) (depth n (k + 1))).size with hPdef
    have hP : P ≤ (2 * n) ^ Dm * (1 + s * Z) := hp.trans (Nat.mul_le_mul_right _ h2)
    calc 1 + s * (Z + P) = (1 + s * Z) + s * P := by ring
      _ ≤ (1 + s * Z) + s * ((2 * n) ^ Dm * (1 + s * Z)) := by gcongr
      _ = (1 + s * (2 * n) ^ Dm) * (1 + s * Z) := by ring
      _ ≤ (2 * n) ^ (Dm + 1) * (2 * n) ^ (k * (Dm + 1)) := by
          apply Nat.mul_le_mul _ ih
          rw [pow_succ]
          have : 1 ≤ (2 * n) ^ Dm := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ = (2 * n) ^ ((k + 1) * (Dm + 1)) := by rw [← pow_add]; ring_nf
theorem forestSize_eq (n : ℕ) :
    forestSize n = Nat.sqrt n * ((treeList n (Nat.sqrt n - 1)).map TreeShape.size).sum := by
  unfold forestSize baseForest
  exact flatMap_rep_sum' _ _
theorem forestSize_bound (n Dm : ℕ) (hn : Nat.sqrt n + 1 ≤ 2 * n)
    (hD : ∀ j, 1 ≤ j → j ≤ Nat.sqrt n → depth n j ≤ Dm) :
    1 + forestSize n ≤ (2 * n) ^ (Nat.sqrt n * (Dm + 1)) := by
  rw [forestSize_eq]
  refine (treeList_size_bound n Dm hn hD (Nat.sqrt n - 1) (by omega)).trans ?_
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_right; omega
theorem decorationEdges_bound (n NB : ℕ) :
    ∀ e ∈ decorationEdges n NB, e.1 < nonisolatedSize n NB ∧ e.2 < nonisolatedSize n NB := by
  intro e he
  unfold decorationEdges at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨u, hu, e', he', rfl⟩ := he
  have hwf : ∀ t ∈ baseForest n, WF t := by
    intro t ht
    unfold baseForest at ht
    simp only [List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨t0, ht0, _, h⟩ := ht
    rw [h]; exact treeList_wf n _ t0 ht0
  have hb := pc_bound (baseForest n) 1 le_rfl hwf e' he'
  have hF : (baseForest n).map TreeShape.size = (baseForest n).map TreeShape.size := rfl
  unfold nonisolatedSize
  have hfs : forestSize n = ((baseForest n).map TreeShape.size).sum := rfl
  rw [← hfs] at hb
  have key : ∀ j, j < 1 + forestSize n →
      (if j = 0 then u else NB + u * forestSize n + j - 1) < NB * (1 + forestSize n) := by
    intro j hj
    split_ifs with h0
    · nlinarith
    · have : u * forestSize n + forestSize n ≤ NB * forestSize n := by
        have := Nat.mul_le_mul_right (forestSize n) (show u + 1 ≤ NB by omega)
        linarith
      rw [Nat.mul_add, Nat.mul_one]
      omega
  exact ⟨key _ hb.1, key _ hb.2⟩
end SignFreeOracle.Separation.LocalExpl
namespace SignFreeOracle.Separation.LocalIso
open SignFreeOracle.Separation
section BFS
variable {V : Type} (B : SimpleGraph V)
theorem acyclic_of_few_edges (H : SimpleGraph V) (hHB : H ≤ B) (g : ℝ) (hg : GirthAtLeast B g)
    (E : Finset (Sym2 V)) (hE : H.edgeSet ⊆ E) (hcard : (E.card : ℝ) < g) : H.IsAcyclic := by
  classical
  intro v c hc
  have h1 := hg v (c.mapLe hHB) (hc.mapLe hHB)
  rw [SimpleGraph.Walk.length_mapLe] at h1
  have h2 : c.length ≤ E.card := by
    rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hc.edges_nodup]
    apply Finset.card_le_card
    intro e he
    rw [List.mem_toFinset] at he
    exact hE (c.edges_subset_edgeSet he)
  have : (c.length : ℝ) ≤ E.card := by exact_mod_cast h2
  linarith
theorem short_paths_support [DecidableEq V] (g : ℝ) (hg : GirthAtLeast B g) {u v : V}
    (p q : B.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : ((p.length + q.length : ℕ) : ℝ) < g) : p.support = q.support := by
  set E : Finset (Sym2 V) := (p.edges ++ q.edges).toFinset
  set H := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hHB : H ≤ B := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hm := hab.1
    simp only [Finset.mem_coe, E, List.mem_toFinset, List.mem_append] at hm
    rcases hm with hm | hm
    · exact p.adj_of_mem_edges hm
    · exact q.adj_of_mem_edges hm
  have hE : H.edgeSet ⊆ E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  have hcard : (E.card : ℝ) < g := by
    have : E.card ≤ p.length + q.length := by
      refine (List.toFinset_card_le _).trans ?_
      simp
    have : (E.card : ℝ) ≤ ((p.length + q.length : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hac := acyclic_of_few_edges B H hHB g hg E hE hcard
  have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨by simp [E, he], ?_⟩
    exact B.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)
  have hqH : ∀ e ∈ q.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨by simp [E, he], ?_⟩
    exact B.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)
  have := (hac.subsingleton_path u v).elim ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
  have h2 := congrArg (fun w : H.Path u v => w.val.support) this
  simpa using h2
theorem snd_eq_of_support_eq {u v : V} (p q : B.Walk u v) (h : p.support = q.support)
    (hp : 1 ≤ p.length) : p.snd = q.snd := by
  have hl : p.length = q.length := by
    have := congrArg List.length h
    simpa using this
  have h1 := SimpleGraph.Walk.getVert_eq_support_getElem? p hp
  have h2 := SimpleGraph.Walk.getVert_eq_support_getElem? q (hl ▸ hp)
  rw [h, ← h2] at h1
  exact Option.some_injective _ h1
theorem pathClosed_walk (r : ℕ) (S : Set V) (hS : PathClosed B r S) {a b : V}
    (w : B.Walk a b) (hw : w.IsPath) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h2 : 2 ≤ w.length) (hr : w.length ≤ r) : ∀ z ∈ w.support, z ∈ S := by
  set l := w.support with hl
  have hcons : l = a :: l.tail := w.cons_tail_support.symm
  have hlen : l.length = w.length + 1 := w.length_support
  have htne : l.tail ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hlast : l.tail.getLast htne = b := by
    rw [← w.getLast_support]
    rw [List.getLast_tail]
  have hsplit : l.tail = l.tail.dropLast ++ [b] := by
    rw [← hlast]; exact (List.dropLast_append_getLast htne).symm
  set inside := l.tail.dropLast
  have hform : l = a :: (inside ++ [b]) := by rw [hcons, ← hsplit]
  have hinlen : inside.length + 2 = w.length + 1 := by
    have := congrArg List.length hform
    simp at this; omega
  have hnd : (a :: (inside ++ [b])).Nodup := by rw [← hform]; exact hw.support_nodup
  have hch : (a :: (inside ++ [b])).IsChain B.Adj := by rw [← hform]; exact w.isChain_adj_support
  have hin := hS a b inside ha hb hab (by omega) (by omega) hnd hch
  intro z hz
  rw [hform] at hz
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | hz | rfl
  · exact ha
  · exact hin z hz
  · exact hb
theorem two_desc [DecidableEq V] (r : ℕ) (S : Set V) (hS : PathClosed B r S) (g : ℝ)
    (hg : GirthAtLeast B g) {x a b : V} (hx : x ∉ S) (p : B.Walk x a) (q : B.Walk x b)
    (ha : a ∈ S) (hb : b ∈ S) (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ z ∈ p.support, z ∈ S → z = a) (hqS : ∀ z ∈ q.support, z ∈ S → z = b)
    (hlen : p.length + q.length ≤ r) (hgl : ((p.length + q.length : ℕ) : ℝ) < g)
    (hsnd : p.snd ≠ q.snd) (hpl : 1 ≤ p.length) (hql : 1 ≤ q.length) : False := by
  by_cases hA : ∃ z ∈ q.support, z ≠ x ∧ z ∈ p.support
  · obtain ⟨z, hzq, hzx, hzp⟩ := hA
    set p' := p.takeUntil z hzp
    set q' := q.takeUntil z hzq
    have hp' : p'.IsPath := hp.takeUntil hzp
    have hq' : q'.IsPath := hq.takeUntil hzq
    have hl1 : p'.length ≤ p.length := p.length_takeUntil_le_length hzp
    have hl2 : q'.length ≤ q.length := q.length_takeUntil_le_length hzq
    have hsup := short_paths_support B g hg p' q' hp' hq' (by
      have : ((p'.length + q'.length : ℕ) : ℝ) ≤ ((p.length + q.length : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add hl1 hl2
      linarith)
    have hp'l : 1 ≤ p'.length := by
      rcases Nat.eq_zero_or_pos p'.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) (Ne.symm hzx)
      · exact h
    have := snd_eq_of_support_eq B p' q' hsup hp'l
    rw [SimpleGraph.Walk.snd_takeUntil hzx, SimpleGraph.Walk.snd_takeUntil hzx] at this
    exact hsnd this
  · push Not at hA
    set w := p.reverse.append q
    have hw : w.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
        SimpleGraph.Walk.support_reverse, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hp.support_nodup, hq.support_nodup.sublist (List.tail_sublist _), ?_⟩
      intro z hz z' hz' hzz
      subst hzz
      rw [List.mem_reverse] at hz
      have hzq : z ∈ q.support := List.mem_of_mem_tail hz'
      by_cases hzx : z = x
      · subst hzx
        have hnd := hq.support_nodup
        rw [← q.cons_tail_support] at hnd
        exact (List.nodup_cons.mp hnd).1 hz'
      · exact hA z hzq hzx hz
    have hab : a ≠ b := by
      intro h
      subst h
      have hax : a ≠ x := fun h => hx (h ▸ ha)
      exact hA a q.end_mem_support hax p.end_mem_support
    have hwl : w.length = p.length + q.length := by simp [w]
    have := pathClosed_walk B r S hS w hw ha hb hab (by omega) (by omega) x (by
      simp [w, SimpleGraph.Walk.support_append])
    exact hx this
end BFS
section Dist
variable {V : Type} [DecidableEq V] (B : SimpleGraph V) (S : Set V)
noncomputable def dS (w : V) : ℕ∞ := ⨅ u : S, B.edist u.val w
theorem dS_exists {x : V} {k : ℕ} (hd : dS B S x = k) : ∃ s ∈ S, B.edist s x = k := by
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    unfold dS at hd
    rw [iInf_of_empty] at hd
    exact ENat.top_ne_natCast k hd
  obtain ⟨u, hu⟩ := ENat.exists_eq_iInf (fun u : S => B.edist u.val x)
  exact ⟨u.val, u.property, by rw [hu]; exact hd⟩
theorem dS_le {s x : V} (hs : s ∈ S) : dS B S x ≤ B.edist s x :=
  iInf_le (fun u : S => B.edist u.val x) ⟨s, hs⟩
theorem dS_zero_iff (x : V) : dS B S x = 0 ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨s, hs, hsx⟩ := dS_exists B S (k := 0) (by simpa using h)
    rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hsx
    exact hsx ▸ hs
  · intro h
    exact le_antisymm ((dS_le B S h).trans (by rw [SimpleGraph.edist_self])) bot_le
theorem dS_adj {x y : V} (h : B.Adj x y) : dS B S y ≤ dS B S x + 1 := by
  rcases eq_or_ne (dS B S x) ⊤ with hx | hx
  · rw [hx]; simp
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hx
  obtain ⟨s, hs, hsx⟩ := dS_exists B S hk.symm
  calc dS B S y ≤ B.edist s y := dS_le B S hs
    _ ≤ B.edist s x + B.edist x y := SimpleGraph.edist_triangle
    _ ≤ dS B S x + 1 := by
        rw [hsx, ← hk]
        gcongr
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]; exact Or.inl h
theorem desc_exists {x : V} {k : ℕ} (hd : dS B S x = k) :
    ∃ s ∈ S, ∃ p : B.Walk x s, p.IsPath ∧ p.length = k ∧
      (∀ z ∈ p.support, dS B S z ≤ k) ∧ (∀ z ∈ p.support, z ≠ x → dS B S z < k) ∧
      (∀ z ∈ p.support, z ∈ S → z = s) := by
  obtain ⟨s, hs, hsx⟩ := dS_exists B S hd
  obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hsx
  refine ⟨s, hs, q.reverse, ?_, by simp [hq], ?_, ?_, ?_⟩
  · apply SimpleGraph.Walk.isPath_of_length_eq_dist
    rw [SimpleGraph.Walk.length_reverse, hq, SimpleGraph.dist, SimpleGraph.edist_comm, hsx]
    simp
  · intro z hz
    set p := q.reverse
    have hsp := p.take_spec hz
    have hl : (p.takeUntil z hz).length + (p.dropUntil z hz).length = k := by
      have := congrArg SimpleGraph.Walk.length hsp
      rw [SimpleGraph.Walk.length_append] at this
      rw [this]; simp [p, hq]
    calc dS B S z ≤ B.edist s z := dS_le B S hs
      _ = B.edist z s := SimpleGraph.edist_comm
      _ ≤ (p.dropUntil z hz).length := SimpleGraph.edist_le _
      _ ≤ k := by exact_mod_cast (by omega : (p.dropUntil z hz).length ≤ k)
  · intro z hz hzx
    set p := q.reverse
    have hsp := p.take_spec hz
    have hl : (p.takeUntil z hz).length + (p.dropUntil z hz).length = k := by
      have := congrArg SimpleGraph.Walk.length hsp
      rw [SimpleGraph.Walk.length_append] at this
      rw [this]; simp [p, hq]
    have ht : 1 ≤ (p.takeUntil z hz).length := by
      rcases Nat.eq_zero_or_pos (p.takeUntil z hz).length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) (Ne.symm hzx)
      · exact h
    calc dS B S z ≤ B.edist s z := dS_le B S hs
      _ = B.edist z s := SimpleGraph.edist_comm
      _ ≤ (p.dropUntil z hz).length := SimpleGraph.edist_le _
      _ < k := by exact_mod_cast (by omega : (p.dropUntil z hz).length < k)
  · intro z hz hzS
    set p := q.reverse
    have hsp := p.take_spec hz
    have hl : (p.takeUntil z hz).length + (p.dropUntil z hz).length = k := by
      have := congrArg SimpleGraph.Walk.length hsp
      rw [SimpleGraph.Walk.length_append] at this
      rw [this]; simp [p, hq]
    have h1 : (k : ℕ∞) ≤ (p.takeUntil z hz).length := by
      rw [← hd]
      calc dS B S x ≤ B.edist z x := dS_le B S hzS
        _ = B.edist x z := SimpleGraph.edist_comm
        _ ≤ _ := SimpleGraph.edist_le _
    have h2 : k ≤ (p.takeUntil z hz).length := by exact_mod_cast h1
    have h3 : (p.dropUntil z hz).length = 0 := by omega
    exact SimpleGraph.Walk.eq_of_length_eq_zero h3
variable (r : ℕ) (hS : PathClosed B r S) (g : ℝ) (hg : GirthAtLeast B g)
include hS hg
theorem unique_parent {x y1 y2 : V} {k : ℕ} (hx : dS B S x = (k + 1 : ℕ))
    (hk : 2 * k + 2 ≤ r) (hkg : ((2 * k + 2 : ℕ) : ℝ) < g)
    (h1 : B.Adj x y1) (h2 : B.Adj x y2) (hd1 : dS B S y1 = k) (hd2 : dS B S y2 = k) :
    y1 = y2 := by
  by_contra hne
  obtain ⟨s1, hs1, p1, hp1, hl1, hz1, -, hS1⟩ := desc_exists B S hd1
  obtain ⟨s2, hs2, p2, hp2, hl2, hz2, -, hS2⟩ := desc_exists B S hd2
  have hxS : x ∉ S := by
    intro h; rw [← dS_zero_iff B S] at h; rw [h] at hx
    have : (0 : ℕ) = k + 1 := by exact_mod_cast hx
    omega
  have hx1 : x ∉ p1.support := by
    intro h; have := hz1 x h; rw [hx] at this
    have : k + 1 ≤ k := by exact_mod_cast this
    omega
  have hx2 : x ∉ p2.support := by
    intro h; have := hz2 x h; rw [hx] at this
    have : k + 1 ≤ k := by exact_mod_cast this
    omega
  apply two_desc B r S hS g hg hxS (SimpleGraph.Walk.cons h1 p1) (SimpleGraph.Walk.cons h2 p2)
    hs1 hs2 (hp1.cons hx1) (hp2.cons hx2)
  · intro z hz hzS
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact absurd hzS hxS
    · exact hS1 z hz hzS
  · intro z hz hzS
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact absurd hzS hxS
    · exact hS2 z hz hzS
  · simp only [SimpleGraph.Walk.length_cons]; omega
  · simp only [SimpleGraph.Walk.length_cons]; rw [hl1, hl2]
    have : ((k + 1 + (k + 1) : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact hkg
  · simpa using hne
  · simp
  · simp
theorem no_level_edge {x y : V} {k : ℕ} (hk1 : 1 ≤ k) (hx : dS B S x = k) (hy : dS B S y = k)
    (hk : 2 * k + 1 ≤ r) (hkg : ((2 * k + 1 : ℕ) : ℝ) < g) : ¬ B.Adj x y := by
  intro hxy
  obtain ⟨s1, hs1, p1, hp1, hl1, hz1, hlt1, hS1⟩ := desc_exists B S hx
  obtain ⟨s2, hs2, p2, hp2, hl2, hz2, hlt2, hS2⟩ := desc_exists B S hy
  have hxS : x ∉ S := by
    intro h; rw [← dS_zero_iff B S] at h; rw [h] at hx
    have : (0 : ℕ∞) = (k : ℕ∞) := hx
    norm_cast at this; omega
  have hx2 : x ∉ p2.support := by
    intro h
    have := hlt2 x h hxy.ne
    rw [hx] at this; exact lt_irrefl _ this
  apply two_desc B r S hS g hg hxS p1 (SimpleGraph.Walk.cons hxy p2) hs1 hs2 hp1 (hp2.cons hx2) hS1
  · intro z hz hzS
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact absurd hzS hxS
    · exact hS2 z hz hzS
  · simp only [SimpleGraph.Walk.length_cons]; omega
  · simp only [SimpleGraph.Walk.length_cons]; rw [hl1, hl2]
    have : ((k + (k + 1) : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact hkg
  · rw [SimpleGraph.Walk.snd_cons]
    intro h
    have hsm : p1.snd ∈ p1.support := p1.getVert_mem_support 1
    have hne : p1.snd ≠ x := by
      have hnil : ¬ p1.Nil := by rw [SimpleGraph.Walk.nil_iff_length_eq]; omega
      exact (p1.adj_snd hnil).ne.symm
    have := hlt1 _ hsm hne
    rw [h, hy] at this; exact lt_irrefl _ this
  · omega
  · simp
end Dist
section TreeIdx
def TAdj (T : TreeShape) (a b : ℕ) : Prop := a ≠ b ∧ ((a, b) ∈ T.edges ∨ (b, a) ∈ T.edges)
theorem treeGraph_adj (T : TreeShape) (i j : Fin T.size) :
    (treeGraph T).Adj i j ↔ TAdj T i.val j.val := by
  unfold treeGraph edgeGraph TAdj
  simp only [ne_eq, Fin.val_inj]
def tot (cs : List TreeShape) : ℕ := (cs.map TreeShape.size).sum
def EWF (T : TreeShape) : Prop := ∀ e ∈ T.edges, e.1 < T.size ∧ e.2 < T.size
theorem pc_append (l1 l2 : List TreeShape) : ∀ off,
    (placeChildren off (l1 ++ l2)).1 = (placeChildren off l1).1 ++ (placeChildren (off + tot l1) l2).1 := by
  induction l1 with
  | nil => intro off; simp [placeChildren, tot]
  | cons t l ih =>
    intro off
    simp only [List.cons_append, placeChildren, ih, List.append_assoc, tot, List.map_cons,
      List.sum_cons]
    rw [Nat.add_assoc]
def sh (k a : ℕ) : ℕ := if a = 0 then 0 else a + k
theorem pc_shift (cs : List TreeShape) : ∀ (off k : ℕ), 1 ≤ off →
    (placeChildren (off + k) cs).1 = (placeChildren off cs).1.map (fun e => (sh k e.1, sh k e.2)) := by
  induction cs with
  | nil => intro off k _; simp [placeChildren]
  | cons t ts ih =>
    intro off k hoff
    simp only [placeChildren, List.map_cons, List.map_append, List.map_map]
    have h1 : off + k + t.size = (off + t.size) + k := by ring
    rw [h1, ih (off + t.size) k (by omega)]
    have h2 : sh k 0 = 0 := by simp [sh]
    have h3 : sh k off = off + k := by simp [sh]; omega
    rw [h2, h3]
    congr 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, sh]
    rw [if_neg (by omega), if_neg (by omega)]
    ext <;> simp <;> ring
theorem pc_rep_mem (P : TreeShape) : ∀ (bb off : ℕ) (e : ℕ × ℕ),
    e ∈ (placeChildren off (List.replicate bb P)).1 ↔
      ∃ j < bb, e = (0, off + j * P.size) ∨
        ∃ e' ∈ P.edges, e = (off + j * P.size + e'.1, off + j * P.size + e'.2) := by
  intro bb
  induction bb with
  | zero => intro off e; simp [placeChildren]
  | succ bb ih =>
    intro off e
    rw [List.replicate_succ]
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rw [ih (off + P.size) e]
    constructor
    · rintro (h | ⟨e', he', rfl⟩ | ⟨j, hj, h⟩)
      · exact ⟨0, by omega, Or.inl (by simp [h])⟩
      · exact ⟨0, by omega, Or.inr ⟨e', he', by simp⟩⟩
      · refine ⟨j + 1, by omega, ?_⟩
        rcases h with h | ⟨e', he', h⟩
        · left; rw [h]; congr 1; ring
        · right; refine ⟨e', he', ?_⟩; rw [h]; ext <;> simp <;> ring
    · rintro ⟨j, hj, h⟩
      rcases j with _ | j
      · rcases h with h | ⟨e', he', h⟩
        · left; simpa using h
        · right; left; exact ⟨e', he', by rw [h]; simp⟩
      · right; right
        refine ⟨j, by omega, ?_⟩
        rcases h with h | ⟨e', he', h⟩
        · left; rw [h]; congr 1; ring
        · right; refine ⟨e', he', ?_⟩; rw [h]; ext <;> simp <;> ring
structure Emb (T : TreeShape) (H : SimpleGraph ℕ) (f : ℕ → ℕ) : Prop where
  inj : ∀ a b, a < T.size → b < T.size → f a = f b → a = b
  adj : ∀ a b, a < T.size → b < T.size → (H.Adj (f a) (f b) ↔ TAdj T a b)
noncomputable def glueF (bb ps : ℕ) (fs : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a = 0 then g 0 else if a ≤ bb * ps then fs ((a - 1) / ps) ((a - 1) % ps) else g (a - bb * ps)
theorem pc_second_ge (cs : List TreeShape) : ∀ off, ∀ e ∈ (placeChildren off cs).1, off ≤ e.2 ∧
    (e.1 = 0 ∨ off ≤ e.1) := by
  induction cs with
  | nil => intro off e he; simp [placeChildren] at he
  | cons t ts ih =>
    intro off e he
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', _, rfl⟩ | he
    · simp
    · simp only; omega
    · have := ih (off + t.size) e he; omega
theorem glue_size (bb : ℕ) (P : TreeShape) (atts : List TreeShape) (m : Bool) :
    (treeNode m (List.replicate bb P ++ atts)).size = (treeNode m atts).size + bb * P.size := by
  simp [treeNode, List.sum_append, List.map_replicate, List.sum_replicate]; ring
theorem glue_edges_mem (bb : ℕ) (P : TreeShape) (atts : List TreeShape) (m : Bool) (e : ℕ × ℕ) :
    e ∈ (treeNode m (List.replicate bb P ++ atts)).edges ↔
      (∃ j < bb, e = (0, 1 + j * P.size) ∨
        ∃ e' ∈ P.edges, e = (1 + j * P.size + e'.1, 1 + j * P.size + e'.2)) ∨
      ∃ e' ∈ (treeNode m atts).edges, e = (sh (bb * P.size) e'.1, sh (bb * P.size) e'.2) := by
  have htot : tot (List.replicate bb P) = bb * P.size := by
    simp [tot, List.map_replicate, List.sum_replicate]
  show e ∈ (placeChildren 1 (List.replicate bb P ++ atts)).1 ↔ _
  rw [pc_append, htot, pc_shift atts 1 _ le_rfl, List.mem_append, pc_rep_mem, List.mem_map]
  simp only [treeNode]
  constructor
  · rintro (h | ⟨e', he', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e', he', rfl⟩
  · rintro (h | ⟨e', he', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e', he', rfl⟩
end TreeIdx
section Glue
theorem divmod_uniq {ps a b x y : ℕ} (hx : x < ps) (hy : y < ps) (h : a * ps + x = b * ps + y) :
    a = b ∧ x = y := by
  have hps : 0 < ps := by omega
  have h1 : (a * ps + x) / ps = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hx, Nat.zero_add]
  have h2 : (b * ps + y) / ps = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hy, Nat.zero_add]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩
theorem sh_zero_iff (K a : ℕ) : sh K a = 0 ↔ a = 0 := by
  unfold sh; split_ifs with h <;> simp [h]
theorem sh_gt (K a : ℕ) (ha : a ≠ 0) : K < sh K a := by
  unfold sh; rw [if_neg ha]; omega
theorem sh_inj (K a b : ℕ) (h : sh K a = sh K b) : a = b := by
  unfold sh at h; split_ifs at h with h1 h2 h2 <;> omega
theorem sh_not_mid (K a x : ℕ) (hx1 : 1 ≤ x) (hxK : x ≤ K) : sh K a ≠ x := by
  intro h
  by_cases ha : a = 0
  · rw [ha] at h; simp [sh] at h; omega
  · have := sh_gt K a ha; omega
variable (bb : ℕ) (P : TreeShape) (atts : List TreeShape) (m : Bool)
theorem r1_le (j i : ℕ) (hj : j < bb) (hi : i < P.size) : 1 + j * P.size + i ≤ bb * P.size := by
  have : (j + 1) * P.size ≤ bb * P.size := Nat.mul_le_mul_right _ hj
  nlinarith
theorem glue_cases (hP : 1 ≤ P.size) (a : ℕ) (ha : a < (treeNode m atts).size + bb * P.size) :
    (∃ a' < (treeNode m atts).size, a = sh (bb * P.size) a') ∨
      (∃ j < bb, ∃ i < P.size, a = 1 + j * P.size + i) := by
  have hA : 1 ≤ (treeNode m atts).size := by simp [treeNode]
  by_cases h0 : a = 0
  · left; exact ⟨0, hA, by simp [sh, h0]⟩
  by_cases hK : a ≤ bb * P.size
  · right
    refine ⟨(a - 1) / P.size, ?_, (a - 1) % P.size, Nat.mod_lt _ (by omega), ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    · have := Nat.div_add_mod (a - 1) P.size
      rw [Nat.mul_comm] at this; omega
  · left
    refine ⟨a - bb * P.size, by omega, ?_⟩
    unfold sh; rw [if_neg (by omega)]; omega
theorem glueF_sh (fs : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a' : ℕ) :
    glueF bb P.size fs g (sh (bb * P.size) a') = g a' := by
  unfold glueF
  by_cases h : a' = 0
  · subst h; simp [sh]
  · have := sh_gt (bb * P.size) a' h
    rw [if_neg (by omega), if_neg (by omega)]
    unfold sh; rw [if_neg h]; congr 1; omega
theorem glueF_r1 (fs : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (j i : ℕ) (hj : j < bb) (hi : i < P.size) :
    glueF bb P.size fs g (1 + j * P.size + i) = fs j i := by
  unfold glueF
  have hle := r1_le bb P j i hj hi
  rw [if_neg (by omega), if_pos hle]
  have hps : 0 < P.size := by omega
  have e1 : 1 + j * P.size + i - 1 = i + P.size * j := by ring_nf; omega
  rw [e1, Nat.add_mul_div_left _ _ hps, Nat.div_eq_of_lt hi, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi, Nat.zero_add]
theorem ta_shsh (hP : 1 ≤ P.size) (hPw : EWF P) (a' b' : ℕ) :
    (sh (bb * P.size) a', sh (bb * P.size) b') ∈ (treeNode m (List.replicate bb P ++ atts)).edges ↔
      (a', b') ∈ (treeNode m atts).edges := by
  rw [glue_edges_mem]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨e', he', h⟩)
    · exfalso
      rcases h with h | ⟨e', he', h⟩
      · simp only [Prod.mk.injEq] at h
        have := r1_le bb P j 0 hj (by omega)
        exact sh_not_mid _ b' _ (by omega) (by omega) h.2
      · simp only [Prod.mk.injEq] at h
        have := (hPw e' he').1
        exact sh_not_mid _ a' _ (by omega) (by have := r1_le bb P j e'.1 hj this; omega) h.1
    · simp only [Prod.mk.injEq] at h
      have h1 := sh_inj _ _ _ h.1
      have h2 := sh_inj _ _ _ h.2
      rw [h1, h2]; exact he'
  · intro h; exact Or.inr ⟨(a', b'), h, rfl⟩
theorem ta_r1r1 (hP : 1 ≤ P.size) (hPw : EWF P) (j i j' i' : ℕ) (hj : j < bb) (hi : i < P.size)
    (hj' : j' < bb) (hi' : i' < P.size) :
    (1 + j * P.size + i, 1 + j' * P.size + i') ∈ (treeNode m (List.replicate bb P ++ atts)).edges ↔
      j = j' ∧ (i, i') ∈ P.edges := by
  rw [glue_edges_mem]
  constructor
  · rintro (⟨j'', hj'', h⟩ | ⟨e', he', h⟩)
    · rcases h with h | ⟨e', he', h⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h
        have hb := hPw e' he'
        obtain ⟨h1, h2⟩ := h
        have u1 := divmod_uniq hi hb.1 (by omega : j * P.size + i = j'' * P.size + e'.1)
        have u2 := divmod_uniq hi' hb.2 (by omega : j' * P.size + i' = j'' * P.size + e'.2)
        refine ⟨u1.1.trans u2.1.symm, ?_⟩
        have : (i, i') = e' := by ext <;> simp [u1.2, u2.2]
        rw [this]; exact he'
    · exfalso
      simp only [Prod.mk.injEq] at h
      exact sh_not_mid _ e'.1 _ (by omega) (r1_le bb P j i hj hi) h.1.symm
  · rintro ⟨rfl, h⟩
    exact Or.inl ⟨j, hj, Or.inr ⟨(i, i'), h, rfl⟩⟩
theorem ta_r1sh (hP : 1 ≤ P.size) (hPw : EWF P) (j i b' : ℕ) (hj : j < bb) (hi : i < P.size) :
    (1 + j * P.size + i, sh (bb * P.size) b') ∉ (treeNode m (List.replicate bb P ++ atts)).edges := by
  rw [glue_edges_mem]
  rintro (⟨j'', hj'', h⟩ | ⟨e', he', h⟩)
  · rcases h with h | ⟨e', he', h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h
      have hb := hPw e' he'
      have := r1_le bb P j'' e'.2 hj'' hb.2
      exact sh_not_mid _ b' _ (by omega) (by omega) h.2
  · simp only [Prod.mk.injEq] at h
    exact sh_not_mid _ e'.1 _ (by omega) (r1_le bb P j i hj hi) h.1.symm
theorem ta_shr1 (hP : 1 ≤ P.size) (hPw : EWF P) (j i b' : ℕ) (hj : j < bb) (hi : i < P.size) :
    (sh (bb * P.size) b', 1 + j * P.size + i) ∈ (treeNode m (List.replicate bb P ++ atts)).edges ↔
      b' = 0 ∧ i = 0 := by
  rw [glue_edges_mem]
  constructor
  · rintro (⟨j'', hj'', h⟩ | ⟨e', he', h⟩)
    · rcases h with h | ⟨e', he', h⟩
      · simp only [Prod.mk.injEq] at h
        refine ⟨(sh_zero_iff _ _).mp h.1, ?_⟩
        have := divmod_uniq hi (by omega : 0 < P.size) (by omega : j * P.size + i = j'' * P.size + 0)
        exact this.2
      · simp only [Prod.mk.injEq] at h
        have hb := hPw e' he'
        have := r1_le bb P j'' e'.1 hj'' hb.1
        exact absurd h.1 (sh_not_mid _ b' _ (by omega) (by omega))
    · exfalso
      simp only [Prod.mk.injEq] at h
      exact sh_not_mid _ e'.2 _ (by omega) (r1_le bb P j i hj hi) h.2.symm
  · rintro ⟨rfl, rfl⟩
    refine Or.inl ⟨j, hj, Or.inl ?_⟩
    simp [sh]
theorem glue_emb (H : SimpleGraph ℕ) (fs : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (hP : 1 ≤ P.size)
    (hPw : EWF P)
    (hfs : ∀ j < bb, Emb P H (fs j)) (hg : Emb (treeNode m atts) H g)
    (hd1 : ∀ j j' i i', j < bb → j' < bb → i < P.size → i' < P.size → fs j i = fs j' i' → j = j')
    (hd2 : ∀ j i a, j < bb → i < P.size → a < (treeNode m atts).size → fs j i ≠ g a)
    (ha1 : ∀ j j' i i', j < bb → j' < bb → i < P.size → i' < P.size → j ≠ j' →
      ¬ H.Adj (fs j i) (fs j' i'))
    (ha2 : ∀ j i a, j < bb → i < P.size → a < (treeNode m atts).size →
      (H.Adj (fs j i) (g a) ↔ i = 0 ∧ a = 0)) :
    Emb (treeNode m (List.replicate bb P ++ atts)) H (glueF bb P.size fs g) := by
  constructor
  · intro a b ha hb hab
    rw [glue_size] at ha hb
    rcases glue_cases bb P atts m hP a ha with ⟨a', ha', rfl⟩ | ⟨j, hj, i, hi, rfl⟩ <;>
      rcases glue_cases bb P atts m hP b hb with ⟨b', hb', rfl⟩ | ⟨j', hj', i', hi', rfl⟩
    · rw [glueF_sh, glueF_sh] at hab
      rw [hg.inj a' b' ha' hb' hab]
    · rw [glueF_sh, glueF_r1 bb P _ _ _ _ hj' hi'] at hab
      exact absurd hab.symm (hd2 j' i' a' hj' hi' ha')
    · rw [glueF_sh, glueF_r1 bb P _ _ _ _ hj hi] at hab
      exact absurd hab (hd2 j i b' hj hi hb')
    · rw [glueF_r1 bb P _ _ _ _ hj hi, glueF_r1 bb P _ _ _ _ hj' hi'] at hab
      have hjj := hd1 j j' i i' hj hj' hi hi' hab
      subst hjj
      rw [(hfs j hj).inj i i' hi hi' hab]
  · intro a b ha hb
    rw [glue_size] at ha hb
    rcases glue_cases bb P atts m hP a ha with ⟨a', ha', rfl⟩ | ⟨j, hj, i, hi, rfl⟩ <;>
      rcases glue_cases bb P atts m hP b hb with ⟨b', hb', rfl⟩ | ⟨j', hj', i', hi', rfl⟩
    · rw [glueF_sh, glueF_sh, hg.adj a' b' ha' hb']
      unfold TAdj
      rw [ta_shsh bb P atts m hP hPw, ta_shsh bb P atts m hP hPw]
      constructor
      · rintro ⟨hne, h⟩; exact ⟨fun h' => hne (sh_inj _ _ _ h'), h⟩
      · rintro ⟨hne, h⟩; exact ⟨fun h' => hne (by rw [h']), h⟩
    · rw [glueF_sh, glueF_r1 bb P _ _ _ _ hj' hi', SimpleGraph.adj_comm, ha2 j' i' a' hj' hi' ha']
      unfold TAdj
      rw [ta_shr1 bb P atts m hP hPw _ _ _ hj' hi']
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
        simp [sh]; omega
      · rintro ⟨_, h | h⟩
        · exact ⟨h.2, h.1⟩
        · exact absurd h (ta_r1sh bb P atts m hP hPw _ _ _ hj' hi')
    · rw [glueF_sh, glueF_r1 bb P _ _ _ _ hj hi, ha2 j i b' hj hi hb']
      unfold TAdj
      rw [ta_shr1 bb P atts m hP hPw _ _ _ hj hi]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
        simp [sh]
      · rintro ⟨_, h | h⟩
        · exact absurd h (ta_r1sh bb P atts m hP hPw _ _ _ hj hi)
        · exact ⟨h.2, h.1⟩
    · rw [glueF_r1 bb P _ _ _ _ hj hi, glueF_r1 bb P _ _ _ _ hj' hi']
      unfold TAdj
      rw [ta_r1r1 bb P atts m hP hPw _ _ _ _ hj hi hj' hi',
        ta_r1r1 bb P atts m hP hPw _ _ _ _ hj' hi' hj hi]
      by_cases hjj : j = j'
      · subst hjj
        rw [(hfs j hj).adj i i' hi hi']
        unfold TAdj
        constructor
        · rintro ⟨hne, h⟩
          refine ⟨fun h' => hne (by omega), ?_⟩
          rcases h with h | h
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
        · rintro ⟨hne, h⟩
          refine ⟨fun h' => hne (by rw [h']), ?_⟩
          rcases h with h | h
          · exact Or.inl h.2
          · exact Or.inr h.2
      · constructor
        · intro h; exact absurd h (ha1 j j' i i' hj hj' hi hi' hjj)
        · rintro ⟨_, h | h⟩
          · exact absurd h.1 hjj
          · exact absurd h.1.symm hjj
end Glue
section YesN
variable (n NB : ℕ) (B : SimpleGraph (Fin NB))
def YN : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ ((∃ (ha : a < NB) (hb : b < NB), B.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
      (a, b) ∈ decorationEdges n NB ∨ (b, a) ∈ decorationEdges n NB)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hu, hv, hb⟩ | he | he
    · exact Or.inl ⟨hv, hu, hb.symm⟩
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩
theorem yes_adj_iff (u v : Fin (2 ^ bits n)) :
    (yesGraph n NB B).Adj u v ↔ (YN n NB B).Adj u.val v.val := by
  show (u ≠ v ∧ _) ↔ (u.val ≠ v.val ∧ _)
  rw [Fin.val_ne_iff]
def dE (F x a : ℕ) : ℕ := if a = 0 then x else NB + x * F + a - 1
theorem decorationEdges_mem (p q : ℕ) :
    (p, q) ∈ decorationEdges n NB ↔ ∃ u < NB, ∃ e ∈ (placeChildren 1 (baseForest n)).1,
      p = dE NB (forestSize n) u e.1 ∧ q = dE NB (forestSize n) u e.2 := by
  unfold decorationEdges dE
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, e, he, h1, h2⟩
    exact ⟨u, hu, e, he, h1.symm, h2.symm⟩
  · rintro ⟨u, hu, e, he, h1, h2⟩
    exact ⟨u, hu, e, he, h1.symm, h2.symm⟩
theorem bf_edge_bound (e : ℕ × ℕ) (he : e ∈ (placeChildren 1 (baseForest n)).1) :
    e.1 ≤ forestSize n ∧ e.2 ≤ forestSize n ∧ 1 ≤ e.2 := by
  have hwf : ∀ t ∈ baseForest n, LocalExpl.WF t := by
    intro t ht
    unfold baseForest at ht
    simp only [List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨t0, ht0, _, h⟩ := ht
    rw [h]; exact LocalExpl.treeList_wf n _ t0 ht0
  have hb := LocalExpl.pc_bound (baseForest n) 1 le_rfl hwf e he
  have hs := pc_second_ge (baseForest n) 1 e he
  have hfs : forestSize n = ((baseForest n).map TreeShape.size).sum := rfl
  rw [← hfs] at hb
  omega
variable {n NB}
theorem dE_ge (F x a : ℕ) (ha : a ≠ 0) : NB ≤ dE NB F x a := by
  unfold dE; rw [if_neg ha]; omega
theorem dE_zero (F x : ℕ) : dE NB (forestSize n) x 0 = x := by simp [dE]
theorem dE_inj {F u u' a a' : ℕ} (hu : u < NB) (hu' : u' < NB) (ha : a ≤ F) (ha' : a' ≤ F)
    (h : dE NB F u a = dE NB F u' a') : u = u' ∧ a = a' := by
  unfold dE at h
  by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
  · subst h0; subst h0'; simp at h; exact ⟨h, rfl⟩
  · rw [if_pos h0, if_neg h0'] at h; omega
  · rw [if_neg h0, if_pos h0'] at h; omega
  · rw [if_neg h0, if_neg h0'] at h
    have hF : 0 < F := by omega
    have := divmod_uniq (ps := F) (a := u) (b := u') (x := a - 1) (y := a' - 1) (by omega) (by omega)
      (by omega)
    omega
variable (n NB)
theorem yn_base (x y : ℕ) (hx : x < NB) (hy : y < NB) :
    (YN n NB B).Adj x y ↔ B.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨_, ⟨_, _, h⟩ | h | h⟩
    · exact h
    · exfalso
      obtain ⟨u, hu, e, he, _, h2⟩ := (decorationEdges_mem n NB _ _).mp h
      have hb := bf_edge_bound n e he
      have := dE_ge (NB := NB) (forestSize n) u e.2 (by omega)
      omega
    · exfalso
      obtain ⟨u, hu, e, he, h1, _⟩ := (decorationEdges_mem n NB _ _).mp h
      have hb := bf_edge_bound n e he
      have := dE_ge (NB := NB) (forestSize n) u e.2 (by omega)
      omega
  · intro h
    refine ⟨fun h' => ?_, Or.inl ⟨hx, hy, h⟩⟩
    subst h'; exact B.loopless.irrefl _ h
theorem yn_deco (x : ℕ) (hx : x < NB) (a b : ℕ) (ha : a ≤ forestSize n) (hb : b ≤ forestSize n) :
    (YN n NB B).Adj (dE NB (forestSize n) x a) (dE NB (forestSize n) x b) ↔
      TAdj (treeNode false (baseForest n)) a b := by
  have hedges : (treeNode false (baseForest n)).edges = (placeChildren 1 (baseForest n)).1 := rfl
  unfold TAdj
  rw [hedges]
  constructor
  · rintro ⟨hne, h | h | h⟩
    · exfalso
      obtain ⟨h1, h2, _⟩ := h
      have ha0 : a = 0 := by by_contra hc; have := dE_ge (NB := NB) (forestSize n) x a hc; omega
      have hb0 : b = 0 := by by_contra hc; have := dE_ge (NB := NB) (forestSize n) x b hc; omega
      subst ha0; subst hb0; exact hne rfl
    · obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
      have hbd := bf_edge_bound n e he
      have u1 := dE_inj hx hu ha hbd.1 h1
      have u2 := dE_inj hx hu hb hbd.2.1 h2
      refine ⟨fun h' => hne (by rw [h']), Or.inl ?_⟩
      rw [u1.2, u2.2]; exact he
    · obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
      have hbd := bf_edge_bound n e he
      have u1 := dE_inj hx hu hb hbd.1 h1
      have u2 := dE_inj hx hu ha hbd.2.1 h2
      refine ⟨fun h' => hne (by rw [h']), Or.inr ?_⟩
      rw [u1.2, u2.2]; exact he
  · rintro ⟨hne, h | h⟩
    · refine ⟨fun h' => hne (dE_inj hx hx ha hb h').2, Or.inr (Or.inl ?_)⟩
      exact (decorationEdges_mem n NB _ _).mpr ⟨x, hx, (a, b), h, rfl, rfl⟩
    · refine ⟨fun h' => hne (dE_inj hx hx ha hb h').2, Or.inr (Or.inr ?_)⟩
      exact (decorationEdges_mem n NB _ _).mpr ⟨x, hx, (b, a), h, rfl, rfl⟩
theorem yn_deco_local (x : ℕ) (hx : x < NB) (a : ℕ) (ha1 : a ≠ 0) (ha : a ≤ forestSize n) (c : ℕ)
    (h : (YN n NB B).Adj (dE NB (forestSize n) x a) c) :
    ∃ b ≤ forestSize n, c = dE NB (forestSize n) x b := by
  have hge := dE_ge (NB := NB) (forestSize n) x a ha1
  rcases h with ⟨_, ⟨h1, _, _⟩ | h | h⟩
  · omega
  · obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
    have hbd := bf_edge_bound n e he
    have u1 := dE_inj hx hu ha hbd.1 h1
    exact ⟨e.2, hbd.2.1, by rw [h2, u1.1]⟩
  · obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
    have hbd := bf_edge_bound n e he
    have u1 := dE_inj hx hu ha hbd.2.1 h2
    exact ⟨e.1, hbd.1, by rw [h1, u1.1]⟩
theorem yn_base_nbr (x : ℕ) (hx : x < NB) (c : ℕ) (h : (YN n NB B).Adj x c) :
    (∃ hc : c < NB, B.Adj ⟨x, hx⟩ ⟨c, hc⟩) ∨ ∃ b, b ≠ 0 ∧ b ≤ forestSize n ∧ c = dE NB (forestSize n) x b := by
  rcases h with ⟨_, ⟨_, hc, hb⟩ | h | h⟩
  · exact Or.inl ⟨hc, hb⟩
  · obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
    have hbd := bf_edge_bound n e he
    have : x = dE NB (forestSize n) x 0 := (dE_zero (forestSize n) x).symm
    rw [this] at h1
    have u1 := dE_inj hx hu (Nat.zero_le _) hbd.1 h1
    right; exact ⟨e.2, by omega, hbd.2.1, by rw [h2, ← u1.1]⟩
  · exfalso
    obtain ⟨u, hu, e, he, h1, h2⟩ := (decorationEdges_mem n NB _ _).mp h
    have hbd := bf_edge_bound n e he
    have := dE_ge (NB := NB) (forestSize n) u e.2 (by omega)
    omega
end YesN
section Tree
variable {NB : ℕ} (B : SimpleGraph (Fin NB)) (S : Set (Fin NB))
noncomputable def dn (y : Fin NB) : ℕ := (dS B S y).toNat
open Classical in
noncomputable def par (y : Fin NB) : Fin NB :=
  if h : ∃ z, B.Adj y z ∧ dn B S z + 1 = dn B S y then Classical.choose h else y
variable (R : ℕ) (hS : PathClosed B (2 * R + 3) S) (g : ℝ) (hg : GirthAtLeast B g)
  (hgR : ((2 * R + 3 : ℕ) : ℝ) < g) (hfin : ∀ y, dS B S y ≠ ⊤)
include hfin in
theorem dS_eq (y : Fin NB) : dS B S y = (dn B S y : ℕ∞) := by
  unfold dn; exact (ENat.coe_toNat (hfin y)).symm
include hfin in
theorem dn_adj {x y : Fin NB} (h : B.Adj x y) : dn B S y ≤ dn B S x + 1 := by
  have := dS_adj B S h
  rw [dS_eq B S hfin x, dS_eq B S hfin y] at this
  exact_mod_cast this
include hfin in
theorem dn_zero_iff (x : Fin NB) : dn B S x = 0 ↔ x ∈ S := by
  rw [← dS_zero_iff B S, dS_eq B S hfin x]; norm_cast
include hfin in
theorem par_spec {y : Fin NB} (hy : 1 ≤ dn B S y) :
    B.Adj y (par B S y) ∧ dn B S (par B S y) + 1 = dn B S y := by
  have hex : ∃ z, B.Adj y z ∧ dn B S z + 1 = dn B S y := by
    obtain ⟨s, hs, p, hp, hl, hz, hlt, _⟩ := desc_exists B S (dS_eq B S hfin y)
    have hnil : ¬ p.Nil := by rw [SimpleGraph.Walk.nil_iff_length_eq]; omega
    have hadj := p.adj_snd hnil
    refine ⟨p.snd, hadj, ?_⟩
    have h1 := hlt p.snd (p.getVert_mem_support 1) (hadj.ne.symm)
    rw [dS_eq B S hfin] at h1
    have h1' : dn B S p.snd < dn B S y := by exact_mod_cast h1
    have h2 := dn_adj B S hfin hadj.symm
    omega
  unfold par
  rw [dif_pos hex]
  exact Classical.choose_spec hex
include hS hg hgR hfin in
theorem par_unique {y z : Fin NB} (hy : dn B S y ≤ R + 1) (hz : B.Adj y z)
    (hzd : dn B S z + 1 = dn B S y) : z = par B S y := by
  have hy1 : 1 ≤ dn B S y := by omega
  obtain ⟨h1, h2⟩ := par_spec B S hfin hy1
  apply unique_parent B S (2 * R + 3) hS g hg (k := dn B S z)
  · rw [dS_eq B S hfin y, ← hzd]
  · omega
  · have : ((2 * dn B S z + 2 : ℕ) : ℝ) ≤ ((2 * R + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  · exact hz
  · exact h1
  · exact dS_eq B S hfin z
  · rw [dS_eq B S hfin]; congr 1; omega
include hS hg hgR hfin in
theorem no_level {x y : Fin NB} (h1 : 1 ≤ dn B S x) (hx : dn B S x ≤ R + 1)
    (hxy : dn B S x = dn B S y) : ¬ B.Adj x y := by
  apply no_level_edge B S (2 * R + 3) hS g hg h1 (dS_eq B S hfin x) (by rw [hxy]; exact dS_eq B S hfin y)
  · omega
  · have : ((2 * dn B S x + 1 : ℕ) : ℝ) ≤ ((2 * R + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
include hS hg hgR hfin in
theorem nbr_cases {y z : Fin NB} (hy : dn B S y ≤ R) (hz : B.Adj y z) :
    (1 ≤ dn B S y ∧ z = par B S y) ∨ (dn B S z = dn B S y + 1 ∧ par B S z = y) ∨
      (dn B S y = 0 ∧ dn B S z = 0) := by
  have h1 := dn_adj B S hfin hz
  have h2 := dn_adj B S hfin hz.symm
  rcases lt_trichotomy (dn B S z) (dn B S y) with h | h | h
  · left
    refine ⟨by omega, par_unique B S R hS g hg hgR hfin (by omega) hz (by omega)⟩
  · by_cases h0 : dn B S y = 0
    · right; right; exact ⟨h0, by omega⟩
    · exact absurd hz (no_level B S R hS g hg hgR hfin (by omega) (by omega) h.symm)
  · right; left
    refine ⟨by omega, ?_⟩
    exact (par_unique B S R hS g hg hgR hfin (by omega) hz.symm (by omega)).symm
def Sub (x : Fin NB) : Set (Fin NB) :=
  {y | dn B S x ≤ dn B S y ∧ dn B S y ≤ R + 1 ∧ (par B S)^[dn B S y - dn B S x] y = x}
include hfin in
theorem par_iter_dn (y : Fin NB) : ∀ j, j ≤ dn B S y - 1 + 1 → 1 ≤ dn B S y →
    j ≤ dn B S y → dn B S ((par B S)^[j] y) = dn B S y - j := by
  intro j
  induction j generalizing y with
  | zero => intros; simp
  | succ j ih =>
    intro _ hy1 hj
    rw [Function.iterate_succ_apply]
    have hp := par_spec B S hfin hy1
    by_cases hj0 : j = 0
    · subst hj0; simp; omega
    have := ih (par B S y) (by omega) (by omega) (by omega)
    rw [this]; omega
include hfin in
theorem dn_iter (y : Fin NB) (j : ℕ) (hj : j ≤ dn B S y) :
    dn B S ((par B S)^[j] y) = dn B S y - j := by
  rcases Nat.eq_zero_or_pos (dn B S y) with h | h
  · have : j = 0 := by omega
    subst this; simp
  · exact par_iter_dn B S hfin y j (by omega) h hj
theorem mem_Sub_self (x : Fin NB) (hx : dn B S x ≤ R + 1) : x ∈ Sub B S R x :=
  ⟨le_rfl, hx, by simp⟩
include hfin in
theorem Sub_eq_of_dn {x y : Fin NB} (hy : y ∈ Sub B S R x) (h : dn B S y = dn B S x) : y = x := by
  obtain ⟨_, _, h3⟩ := hy
  rw [h, Nat.sub_self] at h3; simpa using h3
include hfin in
theorem Sub_disj {c c' y : Fin NB} (hcc : dn B S c = dn B S c') (h1 : y ∈ Sub B S R c)
    (h2 : y ∈ Sub B S R c') : c = c' := by
  obtain ⟨_, _, h3⟩ := h1
  obtain ⟨_, _, h4⟩ := h2
  rw [← h3, ← h4, hcc]
include hS hg hgR hfin in
theorem Sub_step {x y : Fin NB} (hx1 : 1 ≤ dn B S x) (hy : y ∈ Sub B S R x) (hyx : y ≠ x) :
    ∃ c, B.Adj x c ∧ dn B S c = dn B S x + 1 ∧ par B S c = x ∧ y ∈ Sub B S R c := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hlt : dn B S x < dn B S y := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact absurd (Sub_eq_of_dn B S R hfin ⟨h1, h2, h3⟩ h.symm) hyx
    · exact h
  set j := dn B S y - dn B S x with hj
  set c := (par B S)^[j - 1] y with hc
  have hdc : dn B S c = dn B S x + 1 := by
    rw [hc, dn_iter B S hfin y (j - 1) (by omega)]; omega
  have hpc : par B S c = x := by
    rw [hc, ← Function.iterate_succ_apply' (par B S)]
    show (par B S)^[j - 1 + 1] y = x
    rw [Nat.sub_add_cancel (by omega)]
    exact h3
  have hadj := (par_spec B S hfin (y := c) (by omega)).1
  rw [hpc] at hadj
  refine ⟨c, hadj.symm, hdc, hpc, by omega, h2, ?_⟩
  rw [hdc]
  have : dn B S y - (dn B S x + 1) = j - 1 := by omega
  rw [this]
include hfin in
theorem Sub_child {x c y : Fin NB} (hc : dn B S c = dn B S x + 1) (hpc : par B S c = x)
    (hy : y ∈ Sub B S R c) : y ∈ Sub B S R x := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨by omega, h2, ?_⟩
  have : dn B S y - dn B S x = (dn B S y - dn B S c) + 1 := by omega
  rw [this, Function.iterate_succ_apply', h3, hpc]
end Tree
section SubN
variable (n : ℕ) {NB : ℕ} (B : SimpleGraph (Fin NB)) (S : Set (Fin NB)) (R : ℕ)
def SubN (x : Fin NB) : Set ℕ :=
  {v | ∃ y ∈ Sub B S R x, v = y.val} ∪
    {v | ∃ y ∈ Sub B S R x, dn B S y ≤ R ∧ ∃ a, a ≠ 0 ∧ a ≤ forestSize n ∧ v = dE NB (forestSize n) y.val a}
variable (hS : PathClosed B (2 * R + 3) S) (g : ℝ) (hg : GirthAtLeast B g)
  (hgR : ((2 * R + 3 : ℕ) : ℝ) < g) (hfin : ∀ y, dS B S y ≠ ⊤)
include hfin in
theorem SubN_child {x c : Fin NB} (hc : dn B S c = dn B S x + 1) (hpc : par B S c = x) {v : ℕ}
    (hv : v ∈ SubN n B S R c) : v ∈ SubN n B S R x := by
  rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, hyR, a, ha0, haF, rfl⟩
  · exact Or.inl ⟨y, Sub_child B S R hfin hc hpc hy, rfl⟩
  · exact Or.inr ⟨y, Sub_child B S R hfin hc hpc hy, hyR, a, ha0, haF, rfl⟩
include hfin in
theorem SubN_disj {c c' : Fin NB} (hcc : dn B S c = dn B S c') (hne : c ≠ c') {v : ℕ}
    (h1 : v ∈ SubN n B S R c) (h2 : v ∈ SubN n B S R c') : False := by
  rcases h1 with ⟨y, hy, rfl⟩ | ⟨y, hy, _, a, ha0, haF, rfl⟩ <;>
    rcases h2 with ⟨y', hy', h⟩ | ⟨y', hy', _, a', ha0', haF', h⟩
  · rw [Fin.val_inj] at h; subst h; exact hne (Sub_disj B S R hfin hcc hy hy')
  · have := dE_ge (NB := NB) (forestSize n) y'.val a' ha0'; have := y.isLt; omega
  · have := dE_ge (NB := NB) (forestSize n) y.val a ha0; have := y'.isLt; omega
  · have := (dE_inj y.isLt y'.isLt haF haF' h).1
    rw [Fin.val_inj] at this; subst this; exact hne (Sub_disj B S R hfin hcc hy hy')
include hfin in
theorem not_mem_SubN_parent {x c : Fin NB} (hc : dn B S c = dn B S x + 1) :
    x.val ∉ SubN n B S R c ∧ ∀ a, a ≠ 0 → a ≤ forestSize n →
      dE NB (forestSize n) x.val a ∉ SubN n B S R c := by
  have hxS : ∀ y ∈ Sub B S R c, y ≠ x := by
    intro y hy h; subst h; obtain ⟨h1, _, _⟩ := hy; omega
  refine ⟨?_, ?_⟩
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, _, a, ha0, haF, h⟩)
    · rw [Fin.val_inj] at h; exact hxS y hy h.symm
    · have := dE_ge (NB := NB) (forestSize n) y.val a ha0; have := x.isLt; omega
  · intro a ha0 haF
    rintro (⟨y, hy, h⟩ | ⟨y, hy, _, a', ha0', haF', h⟩)
    · have := dE_ge (NB := NB) (forestSize n) x.val a ha0; have := y.isLt; omega
    · have := (dE_inj x.isLt y.isLt haF haF' h).1
      rw [Fin.val_inj] at this; exact hxS y hy this.symm
include hS hg hgR hfin in
theorem SubN_no_edge {x c c' : Fin NB} (hx1 : 1 ≤ dn B S x) (hc : dn B S c = dn B S x + 1)
    (hc' : dn B S c' = dn B S x + 1) (hpc : par B S c = x) (hpc' : par B S c' = x) (hne : c ≠ c')
    {v w : ℕ} (hv : v ∈ SubN n B S R c) (hw : w ∈ SubN n B S R c') :
    ¬ (YN n NB B).Adj v w := by
  intro hadj
  have hcc : dn B S c = dn B S c' := by rw [hc, hc']
  have deco_case : ∀ {v w : ℕ} {c c' : Fin NB}, dn B S c = dn B S c' → c ≠ c' →
      v ∈ SubN n B S R c → w ∈ SubN n B S R c' → (YN n NB B).Adj v w →
      (∃ y ∈ Sub B S R c, dn B S y ≤ R ∧ ∃ a, a ≠ 0 ∧ a ≤ forestSize n ∧
        v = dE NB (forestSize n) y.val a) → False := by
    intro v w c c' hcc hne hv hw hadj ⟨y, hy, _, a, ha0, haF, hva⟩
    rw [hva] at hadj
    obtain ⟨b, hbF, hb⟩ := yn_deco_local n NB B y.val y.isLt a ha0 haF w hadj
    rcases hw with ⟨y', hy', h⟩ | ⟨y', hy', _, a', ha0', haF', h⟩
    · rw [h] at hb
      have hb0 : b = 0 := by
        by_contra hb0; have := dE_ge (NB := NB) (forestSize n) y.val b hb0; have := y'.isLt; omega
      rw [hb0, dE_zero (NB := NB) (forestSize n) y.val, Fin.val_inj] at hb
      subst hb; exact hne (Sub_disj B S R hfin hcc hy hy')
    · rw [h] at hb
      have := (dE_inj y'.isLt y.isLt haF' hbF hb).1
      rw [Fin.val_inj] at this; subst this; exact hne (Sub_disj B S R hfin hcc hy hy')
  rcases hv with ⟨y, hy, rfl⟩ | hvd
  · rcases hw with ⟨y', hy', rfl⟩ | hwd
    · rw [yn_base n NB B _ _ y.isLt y'.isLt] at hadj
      have hyy : B.Adj y y' := hadj
      have hy_ := hy
      have hy_' := hy'
      obtain ⟨hy1, hyR, hy3⟩ := hy_
      obtain ⟨hy1', hyR', hy3'⟩ := hy_'
      have hd1 := dn_adj B S hfin hyy
      have hd2 := dn_adj B S hfin hyy.symm
      by_cases hlev : dn B S y = dn B S y'
      · exact no_level B S R hS g hg hgR hfin (by omega) hyR hlev hyy
      rcases lt_or_gt_of_ne hlev with hlt | hlt
      ·
        have hp := par_unique B S R hS g hg hgR hfin hyR' hyy.symm (by omega)
        by_cases hy'c : y' = c'
        · rw [hy'c, hpc'] at hp; subst hp; omega
        · obtain ⟨d, _, hdd, hpd, hyd⟩ := Sub_step B S R hS g hg hgR hfin (by omega) hy' hy'c
          have hyin : y ∈ Sub B S R c' := by
            refine ⟨?_, by omega, ?_⟩
            · have := hyd.1; omega
            · have hh3 := hy3'
              have e1 : dn B S y' - dn B S c' = (dn B S y - dn B S c') + 1 := by omega
              rw [e1, Function.iterate_succ_apply, ← hp] at hh3; exact hh3
          exact hne (Sub_disj B S R hfin hcc hy hyin)
      · have hp := par_unique B S R hS g hg hgR hfin hyR hyy (by omega)
        by_cases hyc : y = c
        · rw [hyc, hpc] at hp; subst hp; omega
        · have hyin : y' ∈ Sub B S R c := by
            refine ⟨by omega, by omega, ?_⟩
            have hh3 := hy3
            have hdc : dn B S c < dn B S y := by
              rcases eq_or_lt_of_le hy1 with h | h
              · exact absurd (Sub_eq_of_dn B S R hfin hy h.symm) hyc
              · exact h
            have e1 : dn B S y - dn B S c = (dn B S y' - dn B S c) + 1 := by omega
            rw [e1, Function.iterate_succ_apply, ← hp] at hh3; exact hh3
          exact hne (Sub_disj B S R hfin hcc hyin hy')
    · exact deco_case hcc.symm (Ne.symm hne) (Or.inr hwd) (Or.inl ⟨y, hy, rfl⟩) hadj.symm hwd
  · exact deco_case hcc hne (Or.inr hvd) hw hadj hvd
end SubN
section Psi
variable (n : ℕ) {NB : ℕ} (B : SimpleGraph (Fin NB)) (S : Set (Fin NB)) (R : ℕ)
  (hS : PathClosed B (2 * R + 3) S) (g : ℝ) (hg : GirthAtLeast B g)
  (hgR : ((2 * R + 3 : ℕ) : ℝ) < g) (hfin : ∀ y, dS B S y ≠ ⊤)
include hS hg hgR hfin in
theorem SubN_adj_parent {x c : Fin NB} (hx1 : 1 ≤ dn B S x) (hxR : dn B S x ≤ R)
    (hc : dn B S c = dn B S x + 1) (hpc : par B S c = x) {v : ℕ} (hv : v ∈ SubN n B S R c)
    (a : ℕ) (ha : a ≤ forestSize n) :
    (YN n NB B).Adj v (dE NB (forestSize n) x.val a) ↔ v = c.val ∧ a = 0 := by
  have hnm := not_mem_SubN_parent n B S R hfin hc
  constructor
  · intro hadj
    by_cases ha0 : a = 0
    · subst ha0
      rw [dE_zero (NB := NB) (forestSize n)] at hadj
      refine ⟨?_, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, _, a', ha0', haF', rfl⟩
      · rw [yn_base n NB B _ _ y.isLt x.isLt] at hadj
        have hyx : B.Adj x y := (show B.Adj y x from hadj).symm
        rcases nbr_cases B S R hS g hg hgR hfin hxR hyx with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · have := (par_spec B S hfin hx1).2
          obtain ⟨hh, _, _⟩ := hy
          rw [← h] at this; omega
        · have := Sub_eq_of_dn B S R hfin hy (by rw [h1, hc])
          rw [this]
        · omega
      · obtain ⟨b, hbF, hb⟩ := yn_deco_local n NB B y.val y.isLt a' ha0' haF' x.val hadj
        have hb0 : b = 0 := by
          by_contra h; have := dE_ge (NB := NB) (forestSize n) y.val b h; have := x.isLt; omega
        rw [hb0, dE_zero (NB := NB) (forestSize n), Fin.val_inj] at hb
        subst hb
        obtain ⟨hh, _, _⟩ := hy; omega
    · exfalso
      obtain ⟨b, hbF, hb⟩ := yn_deco_local n NB B x.val x.isLt a ha0 ha v hadj.symm
      by_cases hb0 : b = 0
      · rw [hb0, dE_zero (NB := NB) (forestSize n)] at hb; rw [hb] at hv; exact hnm.1 hv
      · rw [hb] at hv; exact hnm.2 b hb0 hbF hv
  · rintro ⟨rfl, rfl⟩
    rw [dE_zero (NB := NB) (forestSize n), yn_base n NB B _ _ c.isLt x.isLt]
    have := (par_spec B S hfin (y := c) (by omega)).1
    rw [hpc] at this; exact this
open Classical in
noncomputable def kids (x : Fin NB) : List (Fin NB) :=
  (Finset.univ.filter (fun y => B.Adj x y ∧ dn B S y = dn B S x + 1)).sort (· ≤ ·)
open Classical in
theorem mem_kids (x c : Fin NB) : c ∈ kids B S x ↔ B.Adj x c ∧ dn B S c = dn B S x + 1 := by
  unfold kids; rw [Finset.mem_sort]; simp
theorem kids_nodup (x : Fin NB) : (kids B S x).Nodup := Finset.sort_nodup _ _
open Classical in
include hS hg hgR hfin in
theorem kids_length (hreg : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n) (x : Fin NB)
    (hx1 : 1 ≤ dn B S x) (hxR : dn B S x ≤ R) : (kids B S x).length = n - 1 := by
  unfold kids
  rw [Finset.length_sort]
  set K := Finset.univ.filter (fun y => B.Adj x y ∧ dn B S y = dn B S x + 1)
  set Nx := Finset.univ.filter (fun y => B.Adj x y)
  have hN : Nx.card = n := by
    rw [← hreg x, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpar := par_spec B S hfin hx1
  have heq : Nx = insert (par B S x) K := by
    ext z
    simp only [Nx, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hz
      rcases nbr_cases B S R hS g hg hgR hfin hxR hz with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨hz, h1⟩
      · omega
    · rintro (rfl | ⟨hz, _⟩)
      · exact hpar.1
      · exact hz
  have hnot : par B S x ∉ K := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ h; omega
  rw [heq, Finset.card_insert_of_notMem hnot] at hN
  omega
include hS hg hgR hfin in
theorem kids_par {x c : Fin NB} (hxR : dn B S x ≤ R) (hc : c ∈ kids B S x) : par B S c = x := by
  rw [mem_kids] at hc
  exact (par_unique B S R hS g hg hgR hfin (by omega) hc.1.symm (by omega)).symm
variable (bb : ℕ) (atts : List TreeShape)
noncomputable def Psi : ℕ → Fin NB → ℕ → ℕ
  | 0, x => fun _ => x.val
  | D + 1, x => glueF bb (perfectDecorated bb atts D).size
      (fun j i => Psi D ((kids B S x).getD j x) i) (dE NB (forestSize n) x.val)
theorem psi_zero_apply (D : ℕ) (x : Fin NB) : Psi n B S bb atts D x 0 = x.val := by
  cases D with
  | zero => rfl
  | succ D => simp [Psi, glueF, dE_zero (NB := NB) (forestSize n)]
theorem pd_succ (D : ℕ) : perfectDecorated bb atts (D + 1) =
    treeNode false (List.replicate bb (perfectDecorated bb atts D) ++ atts) := rfl
theorem deco_emb (x : Fin NB) (hsz : (treeNode false atts).size = 1 + forestSize n)
    (hadj : ∀ a b, TAdj (treeNode false atts) a b ↔ TAdj (treeNode false (baseForest n)) a b) :
    Emb (treeNode false atts) (YN n NB B) (dE NB (forestSize n) x.val) := by
  constructor
  · intro a b ha hb h
    rw [hsz] at ha hb
    exact (dE_inj x.isLt x.isLt (by omega) (by omega) h).2
  · intro a b ha hb
    rw [hsz] at ha hb
    rw [hadj, yn_deco n NB B x.val x.isLt a b (by omega) (by omega)]
include hS hg hgR hfin in
theorem psi_main (hreg : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n) (hbb : bb = n - 1)
    (hsz : (treeNode false atts).size = 1 + forestSize n)
    (hadj : ∀ a b, TAdj (treeNode false atts) a b ↔ TAdj (treeNode false (baseForest n)) a b)
    (hwf : ∀ t ∈ atts, LocalExpl.WF t) :
    ∀ D, ∀ x, D ≤ R → dn B S x + D = R + 1 →
      Emb (perfectDecorated bb atts D) (YN n NB B) (Psi n B S bb atts D x) ∧
      (∀ a < (perfectDecorated bb atts D).size, Psi n B S bb atts D x a ∈ SubN n B S R x) ∧
      (∀ v ∈ SubN n B S R x, ∃ a < (perfectDecorated bb atts D).size, Psi n B S bb atts D x a = v) := by
  intro D
  induction D with
  | zero =>
    intro x _ hx
    have hsz0 : (perfectDecorated bb atts 0).size = 1 := rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b ha hb _; rw [hsz0] at ha hb; omega
    · intro a b ha hb
      rw [hsz0] at ha hb
      have : a = b := by omega
      subst this
      simp only [Psi]
      exact ⟨fun h => absurd h ((YN n NB B).loopless.irrefl _), fun h => absurd rfl h.1⟩
    · intro a _
      exact Or.inl ⟨x, mem_Sub_self B S R x (by omega), rfl⟩
    · intro v hv
      refine ⟨0, by rw [hsz0]; omega, ?_⟩
      rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, hyR, _⟩
      · have : y = x := Sub_eq_of_dn B S R hfin hy (by obtain ⟨h1, h2, _⟩ := hy; omega)
        rw [this]; rfl
      · obtain ⟨h1, _, _⟩ := hy; omega
  | succ D ih =>
    intro x hD hx
    have hx1 : 1 ≤ dn B S x := by omega
    have hxR : dn B S x ≤ R := by omega
    set P := perfectDecorated bb atts D with hPdef
    have hPwf : LocalExpl.WF P := LocalExpl.pd_wf bb atts hwf D
    have hP1 : 1 ≤ P.size := hPwf.1
    have hPw : EWF P := hPwf.2
    set ks := kids B S x with hks
    have hklen : ks.length = bb := by rw [hks, kids_length n B S R hS g hg hgR hfin hreg x hx1 hxR, hbb]
    have hkmem : ∀ j < bb, ks.getD j x ∈ ks := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hkd : ∀ j < bb, dn B S (ks.getD j x) = dn B S x + 1 := fun j hj =>
      ((mem_kids B S x _).mp (hkmem j hj)).2
    have hkp : ∀ j < bb, par B S (ks.getD j x) = x := fun j hj =>
      kids_par B S R hS g hg hgR hfin hxR (hkmem j hj)
    have hkinj : ∀ j j', j < bb → j' < bb → ks.getD j x = ks.getD j' x → j = j' := by
      intro j j' hj hj' h
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
      exact (List.Nodup.getElem_inj_iff (kids_nodup B S x)).mp h
    have IH : ∀ j < bb, Emb P (YN n NB B) (Psi n B S bb atts D (ks.getD j x)) ∧
        (∀ a < P.size, Psi n B S bb atts D (ks.getD j x) a ∈ SubN n B S R (ks.getD j x)) ∧
        (∀ v ∈ SubN n B S R (ks.getD j x), ∃ a < P.size, Psi n B S bb atts D (ks.getD j x) a = v) :=
      fun j hj => ih (ks.getD j x) (by omega) (by rw [hkd j hj]; omega)
    have hpsi : Psi n B S bb atts (D + 1) x = glueF bb P.size
        (fun j i => Psi n B S bb atts D (ks.getD j x) i) (dE NB (forestSize n) x.val) := rfl
    have hge := deco_emb n B atts x hsz hadj
    have hsize : (perfectDecorated bb atts (D + 1)).size = (treeNode false atts).size + bb * P.size := by
      rw [pd_succ, glue_size]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpsi, pd_succ]
      apply glue_emb bb P atts false (YN n NB B) _ _ hP1 hPw (fun j hj => (IH j hj).1) hge
      · intro j j' i i' hj hj' hi hi' h
        by_contra hne
        have hcne : ks.getD j x ≠ ks.getD j' x := fun h' => hne (hkinj j j' hj hj' h')
        exact SubN_disj n B S R hfin (by rw [hkd j hj, hkd j' hj']) hcne
          ((IH j hj).2.1 i hi) (h ▸ (IH j' hj').2.1 i' hi')
      · intro j i a hj hi ha h
        rw [hsz] at ha
        have hm := (IH j hj).2.1 i hi
        rw [h] at hm
        have hnm := not_mem_SubN_parent n B S R hfin (hkd j hj)
        by_cases ha0 : a = 0
        · rw [ha0, dE_zero (NB := NB) (forestSize n)] at hm; exact hnm.1 hm
        · exact hnm.2 a ha0 (by omega) hm
      · intro j j' i i' hj hj' hi hi' hne
        have hcne : ks.getD j x ≠ ks.getD j' x := fun h' => hne (hkinj j j' hj hj' h')
        exact SubN_no_edge n B S R hS g hg hgR hfin hx1 (hkd j hj) (hkd j' hj') (hkp j hj) (hkp j' hj')
          hcne ((IH j hj).2.1 i hi) ((IH j' hj').2.1 i' hi')
      · intro j i a hj hi ha
        rw [hsz] at ha
        rw [SubN_adj_parent n B S R hS g hg hgR hfin hx1 hxR (hkd j hj) (hkp j hj)
          ((IH j hj).2.1 i hi) a (by omega)]
        have h0 : (ks.getD j x).val = Psi n B S bb atts D (ks.getD j x) 0 :=
          (psi_zero_apply n B S bb atts D _).symm
        rw [h0]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨(IH j hj).1.inj i 0 hi hP1 h, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · intro a ha
      rw [hsize] at ha
      rw [hpsi]
      rcases glue_cases bb P atts false hP1 a ha with ⟨a', ha', rfl⟩ | ⟨j, hj, i, hi, rfl⟩
      · rw [glueF_sh]
        rw [hsz] at ha'
        by_cases ha0 : a' = 0
        · rw [ha0, dE_zero (NB := NB) (forestSize n)]; exact Or.inl ⟨x, mem_Sub_self B S R x (by omega), rfl⟩
        · exact Or.inr ⟨x, mem_Sub_self B S R x (by omega), hxR, a', ha0, by omega, rfl⟩
      · rw [glueF_r1 bb P _ _ _ _ hj hi]
        exact SubN_child n B S R hfin (hkd j hj) (hkp j hj) ((IH j hj).2.1 i hi)
    · intro v hv
      have find_kid : ∀ y ∈ Sub B S R x, y ≠ x → ∃ j < bb, y ∈ Sub B S R (ks.getD j x) := by
        intro y hy hyx
        obtain ⟨c, hcadj, hcd, _, hyc⟩ := Sub_step B S R hS g hg hgR hfin hx1 hy hyx
        have hck : c ∈ ks := (mem_kids B S x c).mpr ⟨hcadj, hcd⟩
        obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hck
        refine ⟨j, by omega, ?_⟩
        rw [List.getD_eq_getElem _ _ hj, hjc]; exact hyc
      rw [hsize]
      rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, hyR, a, ha0, haF, rfl⟩
      · by_cases hyx : y = x
        · subst hyx
          refine ⟨0, by have : 1 ≤ (treeNode false atts).size := by simp [treeNode]
                        omega, ?_⟩
          rw [psi_zero_apply]
        · obtain ⟨j, hj, hyj⟩ := find_kid y hy hyx
          obtain ⟨i, hi, hiv⟩ := (IH j hj).2.2 y.val (Or.inl ⟨y, hyj, rfl⟩)
          refine ⟨1 + j * P.size + i, ?_, ?_⟩
          · have := r1_le bb P j i hj hi
            have : 1 ≤ (treeNode false atts).size := by simp [treeNode]
            omega
          · rw [hpsi, glueF_r1 bb P _ _ _ _ hj hi]; exact hiv
      · by_cases hyx : y = x
        · subst hyx
          refine ⟨sh (bb * P.size) a, ?_, ?_⟩
          · unfold sh; rw [if_neg ha0, hsz]; omega
          · rw [hpsi, glueF_sh]
        · obtain ⟨j, hj, hyj⟩ := find_kid y hy hyx
          obtain ⟨i, hi, hiv⟩ := (IH j hj).2.2 _ (Or.inr ⟨y, hyj, hyR, a, ha0, haF, rfl⟩)
          refine ⟨1 + j * P.size + i, ?_, ?_⟩
          · have := r1_le bb P j i hj hi
            have : 1 ≤ (treeNode false atts).size := by simp [treeNode]
            omega
          · rw [hpsi, glueF_r1 bb P _ _ _ _ hj hi]; exact hiv
end Psi
section Blocks
def pre (ts : List TreeShape) (p : ℕ) : ℕ := ((ts.take p).map TreeShape.size).sum
theorem pre_zero (ts : List TreeShape) : pre ts 0 = 0 := by simp [pre]
theorem pre_cons_succ (t : TreeShape) (ts : List TreeShape) (p : ℕ) :
    pre (t :: ts) (p + 1) = t.size + pre ts p := by simp [pre]
theorem pre_succ (ts : List TreeShape) (p : ℕ) (hp : p < ts.length) :
    pre ts (p + 1) = pre ts p + ts[p].size := by
  unfold pre
  rw [List.take_succ, List.getElem?_eq_getElem hp]
  simp only [List.map_append, List.sum_append, Option.toList_some, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
theorem pre_mono (ts : List TreeShape) {p q : ℕ} (h : p ≤ q) : pre ts p ≤ pre ts q := by
  unfold pre
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add]
  simp
theorem pre_lt (ts : List TreeShape) {p q : ℕ} (hp : p < ts.length) (h : p < q) :
    pre ts p + ts[p].size ≤ pre ts q := by
  rw [← pre_succ ts p hp]; exact pre_mono ts h
theorem block_uniq (ts : List TreeShape) {p q i j : ℕ} (hp : p < ts.length) (hq : q < ts.length)
    (hi : i < ts[p].size) (hj : j < ts[q].size) (h : pre ts p + i = pre ts q + j) :
    p = q ∧ i = j := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · have := pre_lt ts hp hpq; omega
  · exact ⟨rfl, by omega⟩
  · have := pre_lt ts hq hpq; omega
theorem block_exists : ∀ (ts : List TreeShape) (a : ℕ), a < (ts.map TreeShape.size).sum →
    ∃ p, ∃ hp : p < ts.length, ∃ i < ts[p].size, a = pre ts p + i
  | [], a, h => by simp at h
  | t :: ts, a, h => by
    by_cases ha : a < t.size
    · exact ⟨0, by simp, a, by simpa using ha, by simp [pre]⟩
    · obtain ⟨p, hp, i, hi, hpi⟩ := block_exists ts (a - t.size) (by simp at h; omega)
      refine ⟨p + 1, by simp; omega, i, by simpa using hi, ?_⟩
      rw [pre_cons_succ]; omega
theorem block_bound (ts : List TreeShape) {p i : ℕ} (hp : p < ts.length) (hi : i < ts[p].size) :
    pre ts p + i < (ts.map TreeShape.size).sum := by
  have h1 := pre_succ ts p hp
  have h2 : pre ts ts.length = (ts.map TreeShape.size).sum := by simp [pre]
  have h3 := pre_mono ts (show p + 1 ≤ ts.length by omega)
  omega
theorem pc_edges_mem : ∀ (ts : List TreeShape) (o x y : ℕ),
    (x, y) ∈ (placeChildren o ts).1 ↔ ∃ p, ∃ hp : p < ts.length,
      (x = 0 ∧ y = o + pre ts p) ∨
      ∃ e ∈ ts[p].edges, x = o + pre ts p + e.1 ∧ y = o + pre ts p + e.2
  | [], o, x, y => by simp [placeChildren]
  | t :: ts, o, x, y => by
    have ih := pc_edges_mem ts (o + t.size) x y
    rw [show (placeChildren o (t :: ts)).1 = (0, o) :: (t.edges.map fun e => (o + e.1, o + e.2)) ++
      (placeChildren (o + t.size) ts).1 from rfl]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨p, hp, h⟩)
      · exact ⟨0, by simp, Or.inl ⟨h1, by simp [pre]; omega⟩⟩
      · exact ⟨0, by simp, Or.inr ⟨e, by simpa using he, by simp [pre]; omega, by simp [pre]; omega⟩⟩
      · refine ⟨p + 1, by simp; omega, ?_⟩
        simp only [List.getElem_cons_succ, pre_cons_succ]
        rcases h with ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨e, he, by omega, by omega⟩
    · rintro ⟨p, hp, h⟩
      cases p with
      | zero =>
        simp only [List.getElem_cons_zero, pre_zero, add_zero] at h
        rcases h with ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨e, he, h1.symm, h2.symm⟩)
      | succ p =>
        right; right
        refine ⟨p, by simp at hp; omega, ?_⟩
        simp only [List.getElem_cons_succ, pre_cons_succ] at h
        rcases h with ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨e, he, by omega, by omega⟩
theorem pc_marks_mem : ∀ (ts : List TreeShape) (o x : ℕ),
    x ∈ (placeChildren o ts).2 ↔ ∃ p, ∃ hp : p < ts.length, ∃ m ∈ ts[p].marked, x = o + pre ts p + m
  | [], o, x => by simp [placeChildren]
  | t :: ts, o, x => by
    have ih := pc_marks_mem ts (o + t.size) x
    rw [show (placeChildren o (t :: ts)).2 = (t.marked.map (o + ·)) ++
      (placeChildren (o + t.size) ts).2 from rfl]
    simp only [List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | ⟨p, hp, m, hm, h⟩)
      · exact ⟨0, by simp, m, by simpa using hm, by simp [pre]; omega⟩
      · refine ⟨p + 1, by simp; omega, m, by simpa using hm, ?_⟩
        rw [pre_cons_succ]; omega
    · rintro ⟨p, hp, m, hm, h⟩
      cases p with
      | zero =>
        simp only [List.getElem_cons_zero, pre_zero, add_zero] at hm h
        exact Or.inl ⟨m, hm, h.symm⟩
      | succ p =>
        simp only [List.getElem_cons_succ, pre_cons_succ] at hm h
        exact Or.inr ⟨p, by simp at hp; omega, m, hm, by omega⟩
theorem pc_erase : ∀ (ts : List TreeShape) (o : ℕ),
    (placeChildren o (ts.map fun t => {t with marked := []})).1 = (placeChildren o ts).1
  | [], o => rfl
  | t :: ts, o => by
    have ih := pc_erase ts (o + t.size)
    show (0, o) :: (t.edges.map fun e => (o + e.1, o + e.2)) ++
      (placeChildren (o + t.size) (ts.map fun t => {t with marked := []})).1 = _
    rw [ih]; rfl
variable (m : Bool) (ts : List TreeShape)
theorem tadj_root (a : ℕ) :
    TAdj (treeNode m ts) 0 a ↔ ∃ p, p < ts.length ∧ a = 1 + pre ts p := by
  unfold TAdj
  show 0 ≠ a ∧ ((0, a) ∈ (placeChildren 1 ts).1 ∨ (a, 0) ∈ (placeChildren 1 ts).1) ↔ _
  rw [pc_edges_mem, pc_edges_mem]
  constructor
  · rintro ⟨_, ⟨p, hp, h⟩ | ⟨p, hp, h⟩⟩
    · rcases h with ⟨_, h⟩ | ⟨e, _, h1, _⟩
      · exact ⟨p, hp, h⟩
      · omega
    · rcases h with ⟨_, h⟩ | ⟨e, _, _, h2⟩ <;> omega
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by omega, Or.inl ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩⟩
theorem tadj_nonroot_edge (hw : ∀ t ∈ ts, EWF t) {x y : ℕ} (hx : x ≠ 0)
    (h : (x, y) ∈ (treeNode m ts).edges) :
    ∃ p, ∃ hp : p < ts.length, ∃ i < ts[p].size, ∃ j < ts[p].size,
      x = 1 + pre ts p + i ∧ y = 1 + pre ts p + j ∧ (i, j) ∈ ts[p].edges := by
  have h' : (x, y) ∈ (placeChildren 1 ts).1 := h
  rw [pc_edges_mem] at h'
  obtain ⟨p, hp, h⟩ := h'
  rcases h with ⟨h1, _⟩ | ⟨e, he, h1, h2⟩
  · exact absurd h1 hx
  · have hb := hw ts[p] (List.getElem_mem hp) e he
    exact ⟨p, hp, e.1, hb.1, e.2, hb.2, h1, h2, he⟩
theorem tadj_block (hw : ∀ t ∈ ts, EWF t) {p q i j : ℕ} (hp : p < ts.length) (hq : q < ts.length)
    (hi : i < ts[p].size) (hj : j < ts[q].size) :
    TAdj (treeNode m ts) (1 + pre ts p + i) (1 + pre ts q + j) ↔ p = q ∧ TAdj ts[p] i j := by
  constructor
  · rintro ⟨hne, hE | hE⟩
    · obtain ⟨r, hr, i', hi', j', hj', h1, h2, he⟩ := tadj_nonroot_edge m ts hw (by omega) hE
      obtain ⟨rfl, rfl⟩ := block_uniq ts hp hr hi hi' (by omega)
      obtain ⟨rfl, rfl⟩ := block_uniq ts hq hr hj hj' (by omega)
      exact ⟨rfl, by omega, Or.inl he⟩
    · obtain ⟨r, hr, i', hi', j', hj', h1, h2, he⟩ := tadj_nonroot_edge m ts hw (by omega) hE
      obtain ⟨rfl, rfl⟩ := block_uniq ts hq hr hj hi' (by omega)
      obtain ⟨rfl, rfl⟩ := block_uniq ts hp hr hi hj' (by omega)
      exact ⟨rfl, by omega, Or.inr he⟩
  · rintro ⟨rfl, hne, hE | hE⟩
    · refine ⟨by omega, Or.inl ?_⟩
      show _ ∈ (placeChildren 1 ts).1
      rw [pc_edges_mem]; exact ⟨p, hp, Or.inr ⟨(i, j), hE, rfl, rfl⟩⟩
    · refine ⟨by omega, Or.inr ?_⟩
      show _ ∈ (placeChildren 1 ts).1
      rw [pc_edges_mem]; exact ⟨p, hp, Or.inr ⟨(j, i), hE, rfl, rfl⟩⟩
theorem tadj_same (hw : ∀ t ∈ ts, EWF t) {p i j : ℕ} (hp : p < ts.length)
    (hi : i < ts[p].size) (hj : j < ts[p].size) :
    TAdj (treeNode m ts) (1 + pre ts p + i) (1 + pre ts p + j) ↔ TAdj ts[p] i j := by
  rw [tadj_block m ts hw hp hp hi hj]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
theorem tadj_diff (hw : ∀ t ∈ ts, EWF t) {p q i j : ℕ} (hp : p < ts.length) (hq : q < ts.length)
    (hi : i < ts[p].size) (hj : j < ts[q].size) (hpq : p ≠ q) :
    ¬ TAdj (treeNode m ts) (1 + pre ts p + i) (1 + pre ts q + j) := by
  rw [tadj_block m ts hw hp hq hi hj]
  exact fun h => hpq h.1
theorem pre_rep_append (bb : ℕ) (P : TreeShape) (atts : List TreeShape) (p : ℕ) (hp : p ≤ bb) :
    pre (List.replicate bb P ++ atts) p = p * P.size := by
  unfold pre
  rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
  simp [Nat.min_eq_left hp]
theorem marks_rep (bb : ℕ) (P : TreeShape) (atts : List TreeShape)
    (hatts : ∀ t ∈ atts, t.marked = []) (x : ℕ) :
    x ∈ (treeNode false (List.replicate bb P ++ atts)).marked ↔
      ∃ j < bb, ∃ mm ∈ P.marked, x = 1 + j * P.size + mm := by
  show x ∈ ([] ++ (placeChildren 1 (List.replicate bb P ++ atts)).2) ↔ _
  rw [List.nil_append, pc_marks_mem]
  constructor
  · rintro ⟨p, hp, mm, hm, rfl⟩
    by_cases hpb : p < bb
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hm
      exact ⟨p, hpb, mm, hm, by rw [pre_rep_append bb P atts p hpb.le]⟩
    · rw [List.getElem_append_right (by simp; omega)] at hm
      rw [hatts _ (List.getElem_mem _)] at hm
      simp at hm
  · rintro ⟨j, hj, mm, hm, rfl⟩
    refine ⟨j, by simp; omega, mm, ?_, by rw [pre_rep_append bb P atts j hj.le]⟩
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; exact hm
end Blocks
section TreeFacts
variable (n : ℕ)
noncomputable def decs : List TreeShape :=
  (treeList n (Nat.sqrt n - 1)).flatMap fun t => List.replicate (Nat.sqrt n) {t with marked := []}
theorem treeList_length : ∀ k, (treeList n k).length = k
  | 0 => rfl
  | k + 1 => by simp [treeList, treeList_length k]
theorem treeList_prefix (j : ℕ) : ∀ k, j ≤ k → treeList n j <+: treeList n k
  | 0, h => by rw [Nat.le_zero.mp h]
  | k + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (treeList_prefix j k (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _
theorem treeList_getElem (m k : ℕ) (hk : k < m) (h : k < (treeList n m).length) :
    (treeList n m)[k] = selfSimilar n (k + 1) := by
  unfold selfSimilar
  have hl : k < (treeList n (k + 1)).length := by rw [treeList_length]; omega
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hl]
  exact ((treeList_prefix n (k + 1) m (by omega)).getElem hl).symm
theorem flatMap_rep_getElem? (s : ℕ) {α : Type} : ∀ (l : List α) (k c : ℕ), c < s →
    (l.flatMap fun t => List.replicate s t)[k * s + c]? = l[k]?
  | [], k, c, _ => by simp
  | t :: l, k, c, hc => by
    rw [List.flatMap_cons]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp; omega)]; simp [hc]
    | succ k =>
      rw [List.getElem?_append_right (by simp; rw [Nat.add_mul, one_mul]; omega)]
      simp only [List.length_replicate, List.getElem?_cons_succ]
      rw [show (k + 1) * s + c - s = k * s + c by rw [Nat.add_mul, one_mul]; omega]
      exact flatMap_rep_getElem? s l k c hc
theorem flatMap_rep_length (s : ℕ) {α : Type} : ∀ (l : List α),
    (l.flatMap fun t => List.replicate s t).length = l.length * s
  | [] => by simp
  | t :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_rep_length s l]; simp; ring
theorem bf_length : (baseForest n).length = (Nat.sqrt n - 1) * Nat.sqrt n := by
  unfold baseForest; rw [flatMap_rep_length, treeList_length]
theorem bf_getElem (k c : ℕ) (hk : k < Nat.sqrt n - 1) (hc : c < Nat.sqrt n)
    (h : k * Nat.sqrt n + c < (baseForest n).length) :
    (baseForest n)[k * Nat.sqrt n + c] = selfSimilar n (k + 1) := by
  have h1 := flatMap_rep_getElem? (Nat.sqrt n) (treeList n (Nat.sqrt n - 1)) k c hc
  have hk' : k < (treeList n (Nat.sqrt n - 1)).length := by rw [treeList_length]; exact hk
  have h2 : (baseForest n)[k * Nat.sqrt n + c]? = some ((treeList n (Nat.sqrt n - 1))[k]) := by
    rw [← List.getElem?_eq_getElem hk']; exact h1
  rw [List.getElem?_eq_getElem h, Option.some_inj] at h2
  rw [h2, treeList_getElem n _ _ hk]
theorem decs_eq : decs n = (baseForest n).map fun t => {t with marked := []} := by
  unfold decs baseForest
  rw [List.map_flatMap]
  simp [List.map_replicate]
theorem decs_size : (treeNode false (decs n)).size = 1 + forestSize n := by
  show 1 + ((decs n).map TreeShape.size).sum = 1 + forestSize n
  rw [decs_eq, List.map_map]; rfl
theorem decs_tadj (a b : ℕ) :
    TAdj (treeNode false (decs n)) a b ↔ TAdj (treeNode false (baseForest n)) a b := by
  have : (treeNode false (decs n)).edges = (treeNode false (baseForest n)).edges := by
    show (placeChildren 1 (decs n)).1 = (placeChildren 1 (baseForest n)).1
    rw [decs_eq, pc_erase]
  unfold TAdj; rw [this]
theorem decs_wf : ∀ t ∈ decs n, LocalExpl.WF t := by
  intro t ht
  unfold decs at ht
  simp only [List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨t0, ht0, _, rfl⟩ := ht
  exact LocalExpl.treeList_wf n _ t0 ht0
theorem decs_marks : ∀ t ∈ decs n, t.marked = [] := by
  intro t ht
  unfold decs at ht
  simp only [List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨t0, _, _, rfl⟩ := ht
  rfl
theorem bf_wf : ∀ t ∈ baseForest n, LocalExpl.WF t := by
  intro t ht
  unfold baseForest at ht
  simp only [List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨t0, ht0, _, h⟩ := ht
  rw [h]; exact LocalExpl.treeList_wf n _ t0 ht0
theorem bf_ewf : ∀ t ∈ baseForest n, EWF t := fun t ht => (bf_wf n t ht).2
theorem treeList_last (k : ℕ) (d : TreeShape) : (treeList n (k + 1)).getD k d =
    perfectDecorated (degree n (k + 1) - 1) ((treeList n k).flatMap fun t =>
        List.replicate (Nat.sqrt n) {t with marked := []}) (depth n (k + 1)) := by
  show (treeList n k ++ [_]).getD k d = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [treeList_length]),
    treeList_length]
  simp
theorem ss_top (hs : 1 ≤ Nat.sqrt n) (hss : Nat.sqrt n * Nat.sqrt n = n) :
    selfSimilar n (Nat.sqrt n) = perfectDecorated (n - 1) (decs n) (depth n (Nat.sqrt n)) := by
  have h := treeList_last n (Nat.sqrt n - 1) (treeNode true [])
  rw [Nat.sub_add_cancel hs] at h
  have hdeg : degree n (Nat.sqrt n) - 1 = n - 1 := by unfold degree; rw [hss]; omega
  unfold selfSimilar
  rw [h, hdeg]; rfl
theorem pd_marks_bound (bb : ℕ) (atts : List TreeShape) (hatts : ∀ t ∈ atts, t.marked = []) :
    ∀ D, ∀ m ∈ (perfectDecorated bb atts D).marked, m < (perfectDecorated bb atts D).size
  | 0, m, hm => by
    have : (perfectDecorated bb atts 0).marked = [0] := rfl
    rw [this] at hm; simp at hm; subst hm; show 0 < 1 + 0; omega
  | D + 1, m, hm => by
    have ih := pd_marks_bound bb atts hatts D
    have hm' : m ∈ (treeNode false (List.replicate bb (perfectDecorated bb atts D) ++ atts)).marked := hm
    rw [marks_rep _ _ _ hatts] at hm'
    obtain ⟨j, hj, mm, hmm, rfl⟩ := hm'
    have h1 := ih mm hmm
    have h2 : (perfectDecorated bb atts (D + 1)).size =
        (treeNode false atts).size + bb * (perfectDecorated bb atts D).size := by
      show (treeNode false (List.replicate bb _ ++ atts)).size = _
      rw [glue_size]
    rw [h2]
    have := r1_le bb (perfectDecorated bb atts D) j mm hj h1
    have : 1 ≤ (treeNode false atts).size := by simp [treeNode]
    omega
end TreeFacts
end SignFreeOracle.Separation.LocalIso
namespace SignFreeOracle.Separation.ATT
open SignFreeOracle.Separation SignFreeOracle.Separation.LocalIso
def PE (t : TreeShape) : Prop := ∀ a, 1 ≤ a → a < t.size → ∃ p, p < a ∧ (p, a) ∈ t.edges
theorem pc_pe : ∀ (ts : List TreeShape) (offset : ℕ), 1 ≤ offset → (∀ t ∈ ts, PE t) →
    ∀ a, offset ≤ a → a < offset + (ts.map TreeShape.size).sum →
      ∃ p, p < a ∧ (p, a) ∈ (placeChildren offset ts).1
  | [], _, _, _ => by intro a h1 h2; simp at h2; omega
  | t :: ts, offset, hoff, hpe => by
    intro a h1 h2
    simp only [List.map_cons, List.sum_cons] at h2
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    by_cases hat : a < offset + t.size
    · by_cases hao : a = offset
      · exact ⟨0, by omega, Or.inl (by rw [hao])⟩
      · obtain ⟨p, hp, he⟩ := hpe t (by simp) (a - offset) (by omega) (by omega)
        refine ⟨offset + p, by omega, Or.inr (Or.inl ⟨(p, a - offset), he, Prod.ext rfl ?_⟩)⟩
        show offset + (a - offset) = a
        omega
    · obtain ⟨p, hp, he⟩ := pc_pe ts (offset + t.size) (by omega)
        (fun t' h' => hpe t' (by simp [h'])) a (by omega) (by omega)
      exact ⟨p, hp, Or.inr (Or.inr he)⟩
theorem treeNode_pe (m : Bool) (cs : List TreeShape) (h : ∀ t ∈ cs, PE t) : PE (treeNode m cs) := by
  intro a h1 h2
  have hs : (treeNode m cs).size = 1 + (cs.map TreeShape.size).sum := rfl
  have he : (treeNode m cs).edges = (placeChildren 1 cs).1 := rfl
  rw [he]
  exact pc_pe cs 1 le_rfl h a h1 (by omega)
theorem pd_pe (b : ℕ) (atts : List TreeShape) (h : ∀ t ∈ atts, PE t) :
    ∀ D, PE (perfectDecorated b atts D)
  | 0 => treeNode_pe true [] (by simp)
  | D + 1 => by
    unfold perfectDecorated
    apply treeNode_pe
    intro t ht
    rcases List.mem_append.mp ht with h1 | h1
    · rw [List.eq_of_mem_replicate h1]; exact pd_pe b atts h D
    · exact h t h1
theorem treeList_pe (n : ℕ) : ∀ k, ∀ t ∈ treeList n k, PE t
  | 0 => by simp [treeList]
  | k + 1 => by
    intro t ht
    simp only [treeList, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact treeList_pe n k t ht
    · apply pd_pe
      intro t' ht'
      simp only [List.mem_flatMap, List.mem_replicate] at ht'
      obtain ⟨t0, ht0, _, rfl⟩ := ht'
      exact treeList_pe n k t0 ht0
theorem bf_node_pe (n : ℕ) : PE (treeNode false (baseForest n)) := by
  apply treeNode_pe
  intro t ht
  unfold baseForest at ht
  simp only [List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨t0, ht0, _, h⟩ := ht
  rw [h]; exact treeList_pe n _ t0 ht0
theorem deco_has_nbr (n NB : ℕ) (B : SimpleGraph (Fin NB)) (y : ℕ) (hy : y < NB) (a : ℕ)
    (ha1 : 1 ≤ a) (ha : a ≤ forestSize n) :
    ∃ b ≤ forestSize n, (YN n NB B).Adj (dE NB (forestSize n) y a) (dE NB (forestSize n) y b) := by
  have hs : (treeNode false (baseForest n)).size = 1 + forestSize n := rfl
  obtain ⟨p, hp, he⟩ := bf_node_pe n a ha1 (by omega)
  refine ⟨p, by omega, ?_⟩
  rw [yn_deco n NB B y hy a p ha (by omega)]
  exact ⟨by omega, Or.inr he⟩
section Copy
variable (n : ℕ) {NB : ℕ} (B : SimpleGraph (Fin NB)) (S : Set (Fin NB)) (R : ℕ)
  (hS : PathClosed B (2 * R + 3) S) (g : ℝ) (hg : GirthAtLeast B g)
  (hgR : ((2 * R + 3 : ℕ) : ℝ) < g) (hfin : ∀ y, dS B S y ≠ ⊤)
  (hreg : ∀ v, Nat.card {u : Fin NB // B.Adj v u} = n)
include hS hg hgR hfin hreg in
theorem psi_marks : ∀ D (x : Fin NB), D ≤ R → dn B S x + D = R + 1 →
    ∀ a < (perfectDecorated (n - 1) (decs n) D).size,
      (a ∈ (perfectDecorated (n - 1) (decs n) D).marked ↔
        ∃ h : Psi n B S (n - 1) (decs n) D x a < NB, dn B S ⟨_, h⟩ = R + 1) := by
  intro D
  induction D with
  | zero =>
    intro x _ hx a ha
    have hsz0 : (perfectDecorated (n - 1) (decs n) 0).size = 1 := rfl
    have ha0 : a = 0 := by omega
    subst ha0
    have hm : (perfectDecorated (n - 1) (decs n) 0).marked = [0] := rfl
    rw [hm]
    simp only [List.mem_singleton, true_iff]
    exact ⟨x.isLt, by show dn B S x = R + 1; omega⟩
  | succ D ih =>
    intro x hD hx a ha
    set P := perfectDecorated (n - 1) (decs n) D with hPdef
    have hPwf : LocalExpl.WF P := LocalExpl.pd_wf (n - 1) (decs n) (decs_wf n) D
    have hx1 : 1 ≤ dn B S x := by omega
    have hxR : dn B S x ≤ R := by omega
    set ks := kids B S x with hks
    have hklen : ks.length = n - 1 := kids_length n B S R hS g hg hgR hfin hreg x hx1 hxR
    have hkmem : ∀ j < n - 1, ks.getD j x ∈ ks := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hkd : ∀ j < n - 1, dn B S (ks.getD j x) = dn B S x + 1 := fun j hj =>
      ((mem_kids B S x _).mp (hkmem j hj)).2
    have hpsi : Psi n B S (n - 1) (decs n) (D + 1) x = glueF (n - 1) P.size
        (fun j i => Psi n B S (n - 1) (decs n) D (ks.getD j x) i) (dE NB (forestSize n) x.val) := rfl
    have hsize : (perfectDecorated (n - 1) (decs n) (D + 1)).size =
        (treeNode false (decs n)).size + (n - 1) * P.size := by rw [pd_succ, glue_size]
    have hmk : ∀ y, y ∈ (perfectDecorated (n - 1) (decs n) (D + 1)).marked ↔
        ∃ j < n - 1, ∃ mm ∈ P.marked, y = 1 + j * P.size + mm := by
      intro y; rw [pd_succ]; exact marks_rep (n - 1) P (decs n) (decs_marks n) y
    rw [hsize] at ha
    rcases glue_cases (n - 1) P (decs n) false hPwf.1 a ha with ⟨a', ha', rfl⟩ | ⟨j, hj, i, hi, rfl⟩
    · rw [hpsi, glueF_sh]
      constructor
      · intro hm
        exfalso
        obtain ⟨j, hj, mm, hmm, he⟩ := (hmk _).mp hm
        have hmm' := pd_marks_bound (n - 1) (decs n) (decs_marks n) D mm hmm
        exact sh_not_mid ((n - 1) * P.size) a' _ (by omega) (r1_le (n - 1) P j mm hj hmm') he
      · rintro ⟨h, hd⟩
        exfalso
        by_cases ha0 : a' = 0
        · subst ha0
          have : (⟨dE NB (forestSize n) x.val 0, h⟩ : Fin NB) = x := by
            ext; exact dE_zero (n := n) (NB := NB) (forestSize n) x.val
          rw [this] at hd; omega
        · have := dE_ge (NB := NB) (forestSize n) x.val a' ha0; omega
    · rw [hpsi, glueF_r1 (n - 1) P _ _ _ _ hj hi]
      have key : (∃ j' < n - 1, ∃ mm ∈ P.marked, 1 + j * P.size + i = 1 + j' * P.size + mm) ↔
          i ∈ P.marked := by
        constructor
        · rintro ⟨j', hj', mm, hmm, he⟩
          have hmm' := pd_marks_bound (n - 1) (decs n) (decs_marks n) D mm hmm
          obtain ⟨-, rfl⟩ := divmod_uniq (ps := P.size) (a := j) (b := j') hi hmm' (by omega)
          exact hmm
        · intro hm; exact ⟨j, hj, i, hm, rfl⟩
      rw [hmk, key]
      exact ih (ks.getD j x) (by omega) (by rw [hkd j hj]; omega) i hi
include hfin in
theorem Sub_par {v y : Fin NB} (hy : y ∈ LocalIso.Sub B S R v) (hyv : y ≠ v) :
    par B S y ∈ LocalIso.Sub B S R v ∧ 1 ≤ dn B S y := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hlt : dn B S v < dn B S y := by
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exfalso; rw [← h, Nat.sub_self] at h3; exact hyv h3
    · exact h
  have hp := par_spec B S hfin (y := y) (by omega)
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  have : dn B S y - dn B S v = (dn B S (par B S y) - dn B S v) + 1 := by omega
  rw [this, Function.iterate_succ_apply] at h3
  exact h3
theorem Sub_kid {v y z : Fin NB} (hy : y ∈ LocalIso.Sub B S R v) (hz : dn B S z = dn B S y + 1)
    (hpz : par B S z = y) (hzR : dn B S z ≤ R + 1) : z ∈ LocalIso.Sub B S R v := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨by omega, hzR, ?_⟩
  have : dn B S z - dn B S v = (dn B S y - dn B S v) + 1 := by omega
  rw [this, Function.iterate_succ_apply, hpz]
  exact h3
include hS hg hgR hfin in
theorem copy_closed {v : Fin NB} {w : ℕ} (hw : w ∈ SubN n B S R v)
    (hwv : w ≠ v.val) (hleaf : ¬ ∃ h : w < NB, dn B S ⟨w, h⟩ = R + 1) {c : ℕ}
    (hc : (YN n NB B).Adj w c) : c ∈ SubN n B S R v := by
  rcases hw with ⟨y, hy, rfl⟩ | ⟨y, hy, hyR, a, ha0, haF, rfl⟩
  · have hyv : y ≠ v := fun h => hwv (by rw [h])
    obtain ⟨hpy, hy1⟩ := Sub_par B S R hfin hy hyv
    have hyR : dn B S y ≤ R := by
      obtain ⟨_, h2, _⟩ := hy
      rcases Nat.lt_or_ge (dn B S y) (R + 1) with h | h
      · omega
      · exact absurd ⟨y.isLt, by simpa using (show dn B S y = R + 1 by omega)⟩ hleaf
    rcases yn_base_nbr n NB B y.val y.isLt c hc with ⟨hcN, hadj⟩ | ⟨b, hb0, hbF, rfl⟩
    · rcases nbr_cases B S R hS g hg hgR hfin (y := y) (z := ⟨c, hcN⟩) hyR (by simpa using hadj) with
        ⟨_, hz⟩ | ⟨hz1, hz2⟩ | ⟨hz, _⟩
      · exact Or.inl ⟨par B S y, hpy, by rw [← hz]⟩
      · exact Or.inl ⟨⟨c, hcN⟩, Sub_kid B S R hy hz1 hz2 (by omega), rfl⟩
      · obtain ⟨h1, _, _⟩ := hy; omega
    · exact Or.inr ⟨y, hy, hyR, b, hb0, hbF, rfl⟩
  · obtain ⟨b, hbF, rfl⟩ := yn_deco_local n NB B y.val y.isLt a ha0 haF c hc
    by_cases hb0 : b = 0
    · subst hb0; rw [dE_zero (n := n) (NB := NB) (forestSize n)]; exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, hyR, b, hb0, hbF, rfl⟩
include hS hg hgR hfin in
theorem root_nbrs {v : Fin NB} (hv : dn B S v = 1) (hR : 1 ≤ R) {c : ℕ}
    (hc : (YN n NB B).Adj v.val c) : c = (par B S v).val ∨ c ∈ SubN n B S R v := by
  rcases yn_base_nbr n NB B v.val v.isLt c hc with ⟨hcN, hadj⟩ | ⟨b, hb0, hbF, rfl⟩
  · rcases nbr_cases B S R hS g hg hgR hfin (y := v) (z := ⟨c, hcN⟩) (by omega) (by simpa using hadj) with
      ⟨_, hz⟩ | ⟨hz1, hz2⟩ | ⟨hz, _⟩
    · left; rw [← hz]
    · right; exact Or.inl ⟨⟨c, hcN⟩, Sub_kid B S R (mem_Sub_self B S R v (by omega)) hz1 hz2 (by omega), rfl⟩
    · omega
  · right; exact Or.inr ⟨v, mem_Sub_self B S R v (by omega), by omega, b, hb0, hbF, rfl⟩
include hS hg hgR hfin in
theorem SubN_base {v : Fin NB} {w : ℕ} (hw : w ∈ SubN n B S R v) (hwN : w < NB) :
    (⟨w, hwN⟩ : Fin NB) ∈ LocalIso.Sub B S R v := by
  rcases hw with ⟨y, hy, rfl⟩ | ⟨y, hy, hyR, a, ha0, haF, rfl⟩
  · exact hy
  · exfalso; have := dE_ge (NB := NB) (forestSize n) y.val a ha0; omega
include hS hg hgR hfin hreg in
theorem copy_facts {v : Fin NB} (hv : dn B S v = 1) (hR : 1 ≤ R) :
    let T := perfectDecorated (n - 1) (decs n) R
    let E := Psi n B S (n - 1) (decs n) R v
    Emb T (YN n NB B) E ∧ (∀ a < T.size, E a ∈ SubN n B S R v) ∧
    (∀ w ∈ SubN n B S R v, ∃ a < T.size, E a = w) ∧ E 0 = v.val ∧
    (∀ a < T.size, a ≠ 0 → a ∉ T.marked → ∀ c, (YN n NB B).Adj (E a) c ↔ ∃ b < T.size, TAdj T a b ∧ c = E b) ∧
    (∀ c, (YN n NB B).Adj v.val c ↔ c = (par B S v).val ∨ ∃ b < T.size, TAdj T 0 b ∧ c = E b) ∧
    (∀ a < T.size, a ∈ T.marked → ∀ x, (YN n NB B).Adj x (E a) → (∃ hx : x < NB, dn B S ⟨x, hx⟩ ≤ R) →
      ∃ b < T.size, x = E b) ∧
    (∀ a < T.size, a ∈ T.marked → ∃ h : E a < NB, dn B S ⟨E a, h⟩ = R + 1) ∧
    (∀ a < T.size, ∃ c, (YN n NB B).Adj (E a) c) := by
  intro T E
  obtain ⟨hE, hIm, hSur⟩ := psi_main n B S R hS g hg hgR hfin (n - 1) (decs n) hreg rfl (decs_size n)
    (decs_tadj n) (decs_wf n) R v le_rfl (by omega)
  have hMk := psi_marks n B S R hS g hg hgR hfin hreg R v le_rfl (by omega)
  have hT1 : 1 ≤ T.size := (LocalExpl.pd_wf (n - 1) (decs n) (decs_wf n) R).1
  have h0 : E 0 = v.val := psi_zero_apply n B S (n - 1) (decs n) R v
  have hne : ∀ a < T.size, a ≠ 0 → E a ≠ v.val := by
    intro a ha ha0 h; rw [← h0] at h; exact ha0 (hE.inj a 0 ha hT1 h)
  have hpv1 := par_spec B S hfin (y := v) (by omega)
  have toE : ∀ a < T.size, ∀ c, (YN n NB B).Adj (E a) c → ∀ b < T.size, c = E b → TAdj T a b := by
    intro a ha c hc b hb hcb; rw [hcb] at hc; exact (hE.adj a b ha hb).mp hc
  refine ⟨hE, hIm, hSur, h0, ?_, ?_, ?_, fun a ha hm => (hMk a ha).mp hm, ?_⟩
  · intro a ha ha0 hm c
    constructor
    · intro hc
      have hcl := copy_closed n B S R hS g hg hgR hfin (hIm a ha) (hne a ha ha0)
        (fun h => hm ((hMk a ha).mpr h)) hc
      obtain ⟨b, hb, rfl⟩ := hSur c hcl
      exact ⟨b, hb, toE a ha _ hc b hb rfl, rfl⟩
    · rintro ⟨b, hb, htab, rfl⟩; exact (hE.adj a b ha hb).mpr htab
  · intro c
    constructor
    · intro hc
      rcases root_nbrs n B S R hS g hg hgR hfin hv hR hc with h | hcl
      · exact Or.inl h
      · obtain ⟨b, hb, rfl⟩ := hSur c hcl
        rw [← h0] at hc
        exact Or.inr ⟨b, hb, toE 0 hT1 _ hc b hb rfl, rfl⟩
    · rintro (rfl | ⟨b, hb, htab, rfl⟩)
      · rw [yn_base n NB B v.val _ v.isLt (par B S v).isLt]; exact hpv1.1
      · rw [← h0]; exact (hE.adj 0 b hT1 hb).mpr htab
  · intro a ha hm x hx hxx
    obtain ⟨hxN, hxR⟩ := hxx
    obtain ⟨hyN, hyd⟩ := (hMk a ha).mp hm
    have hyS := SubN_base n B S R hS g hg hgR hfin (hIm a ha) hyN
    have hyv : (⟨Psi n B S (n - 1) (decs n) R v a, hyN⟩ : Fin NB) ≠ v := by
      intro h
      have : dn B S ⟨Psi n B S (n - 1) (decs n) R v a, hyN⟩ = dn B S v := by rw [h]
      omega
    have hadj : B.Adj ⟨Psi n B S (n - 1) (decs n) R v a, hyN⟩ ⟨x, hxN⟩ := (yn_base n NB B (Psi n B S (n - 1) (decs n) R v a) x hyN hxN).mp hx.symm
    have hdx := dn_adj B S hfin hadj.symm
    have hpx : (⟨x, hxN⟩ : Fin NB) = par B S ⟨Psi n B S (n - 1) (decs n) R v a, hyN⟩ :=
      par_unique B S R hS g hg hgR hfin (by omega) hadj (by omega)
    obtain ⟨hpS, _⟩ := Sub_par B S R hfin hyS hyv
    obtain ⟨b, hb, hbe⟩ := hSur x (Or.inl ⟨_, hpS, by rw [← hpx]⟩)
    exact ⟨b, hb, hbe.symm⟩
  · intro a ha
    by_cases ha0 : a = 0
    · subst ha0; rw [h0]; exact ⟨(par B S v).val, (yn_base n NB B v.val _ v.isLt (par B S v).isLt).mpr hpv1.1⟩
    · rcases hIm a ha with ⟨y, hy, hya⟩ | ⟨y, hy, hyR, a', ha0', haF, hya⟩
      · have hyv : y ≠ v := by intro h; rw [h] at hya; exact hne a ha ha0 hya
        obtain ⟨_, hy1⟩ := Sub_par B S R hfin hy hyv
        have hp := par_spec B S hfin hy1
        exact ⟨(par B S y).val, by show (YN n NB B).Adj (Psi n B S (n - 1) (decs n) R v a) _; rw [hya, yn_base n NB B y.val _ y.isLt (par B S y).isLt]; exact hp.1⟩
      · obtain ⟨b, _, hb⟩ := deco_has_nbr n NB B y.val y.isLt a' (by omega) haF
        exact ⟨_, by show (YN n NB B).Adj (Psi n B S (n - 1) (decs n) R v a) _; rw [hya]; exact hb⟩
end Copy
end SignFreeOracle.Separation.ATT
namespace SignFreeOracle.Separation.ATT
open SignFreeOracle.Separation SignFreeOracle.Separation.LocalIso
theorem closure_sub {V : Type} (G : SimpleGraph V) (r : ℕ) (X : Set V) : X ⊆ closure G r X := by
  intro x hx
  unfold closure
  exact Set.mem_iInter₂.mpr (fun S hS => hS.1 hx)
theorem closure_pc {V : Type} (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    PathClosed G r (closure G r X) := by
  intro a b inside ha hb hab h1 h2 hnd hch v hv
  unfold closure at *
  rw [Set.mem_iInter₂] at ha hb ⊢
  intro S hS
  exact hS.2 a b inside (ha S hS) (hb S hS) hab h1 h2 hnd hch v hv
section Proj
variable (n NB : ℕ)
theorem noniso_eq : nonisolatedSize n NB = NB + NB * forestSize n := by
  unfold nonisolatedSize; ring
theorem dE_lt (u a : ℕ) (hu : u < NB) (ha : a ≤ forestSize n) :
    dE NB (forestSize n) u a < nonisolatedSize n NB := by
  rw [noniso_eq]
  unfold dE
  split_ifs with h0
  · omega
  · have := Nat.mul_le_mul_right (forestSize n) (show u + 1 ≤ NB by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
theorem proj_base (x : Fin (2 ^ bits n)) (h : x.val < NB) :
    baseProjection n NB x = some ⟨x.val, h⟩ := by
  unfold baseProjection; rw [dif_pos h]
theorem proj_dE (x : Fin (2 ^ bits n)) (y a : ℕ) (hy : y < NB) (ha1 : 1 ≤ a)
    (ha : a ≤ forestSize n) (hx : x.val = dE NB (forestSize n) y a) :
    baseProjection n NB x = some ⟨y, hy⟩ := by
  have hlt := dE_lt n NB y a hy ha
  rw [← hx] at hlt
  unfold dE at hx; rw [if_neg (by omega)] at hx
  have hF : 0 < forestSize n := by omega
  unfold baseProjection
  rw [dif_neg (by omega), if_pos hlt]
  have hj : (x.val - NB) / forestSize n = y := by
    have : x.val - NB = (a - 1) + forestSize n * y := by rw [hx, Nat.mul_comm]; omega
    rw [this, Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt (by omega)]; simp
  dsimp only
  simp only [hj, dif_pos hy]
theorem proj_none (x : Fin (2 ^ bits n)) (h : baseProjection n NB x = none) :
    nonisolatedSize n NB ≤ x.val := by
  unfold baseProjection at h
  by_contra hc
  rw [not_le] at hc
  by_cases h1 : x.val < NB
  · rw [dif_pos h1] at h; cases h
  · rw [dif_neg h1, if_pos hc] at h
    rw [noniso_eq] at hc
    have hF : 0 < forestSize n := by
      rcases Nat.eq_zero_or_pos (forestSize n) with h0 | h0
      · rw [h0] at hc; omega
      · exact h0
    have hj : (x.val - NB) / forestSize n < NB := by
      rw [Nat.div_lt_iff_lt_mul hF]; omega
    dsimp only at h
    rw [dif_pos hj] at h; cases h
theorem proj_some (x : Fin (2 ^ bits n)) (w : Fin NB) (h : baseProjection n NB x = some w) :
    x.val < nonisolatedSize n NB ∧ (x.val = w.val ∨
      ∃ a, 1 ≤ a ∧ a ≤ forestSize n ∧ x.val = dE NB (forestSize n) w.val a) := by
  unfold baseProjection at h
  rw [noniso_eq]
  by_cases h1 : x.val < NB
  · rw [dif_pos h1] at h
    cases h
    exact ⟨by omega, Or.inl rfl⟩
  · rw [dif_neg h1] at h
    by_cases h2 : x.val < nonisolatedSize n NB
    · rw [if_pos h2] at h
      rw [noniso_eq] at h2
      dsimp only at h
      by_cases hj : (x.val - NB) / forestSize n < NB
      · rw [dif_pos hj] at h
        cases h
        have hF : 0 < forestSize n := by
          rcases Nat.eq_zero_or_pos (forestSize n) with h0 | h0
          · rw [h0] at h2; omega
          · exact h0
        have hdm := Nat.div_add_mod (x.val - NB) (forestSize n)
        have hml := Nat.mod_lt (x.val - NB) hF
        refine ⟨by omega, Or.inr ⟨(x.val - NB) % forestSize n + 1, by omega, by omega, ?_⟩⟩
        unfold dE
        rw [if_neg (by omega)]
        simp only
        rw [Nat.mul_comm]
        omega
      · rw [dif_neg hj] at h; cases h
    · rw [if_neg h2] at h; cases h
variable (B : SimpleGraph (Fin NB))
theorem yn_iso (c d : ℕ) (hc : nonisolatedSize n NB ≤ c) : ¬ (YN n NB B).Adj c d := by
  have hNB : NB ≤ nonisolatedSize n NB := by rw [noniso_eq]; omega
  rintro ⟨_, ⟨hcN, _, _⟩ | h | h⟩
  · omega
  · obtain ⟨u, hu, e, he, h1, _⟩ := (decorationEdges_mem n NB _ _).mp h
    have hb := bf_edge_bound n e he
    have := dE_lt n NB u e.1 hu hb.1; omega
  · obtain ⟨u, hu, e, he, _, h2⟩ := (decorationEdges_mem n NB _ _).mp h
    have hb := bf_edge_bound n e he
    have := dE_lt n NB u e.2 hu hb.2.1; omega
theorem bd_some (S : Set (Fin NB)) (x : Fin (2 ^ bits n)) (w : Fin NB)
    (h : baseProjection n NB x = some w) : baseDistance n NB B S x = dS B S w := by
  unfold baseDistance; rw [h]; rfl
theorem bd_none (S : Set (Fin NB)) (x : Fin (2 ^ bits n))
    (h : baseProjection n NB x = none) : baseDistance n NB B S x = ⊤ := by
  unfold baseDistance; rw [h]
theorem SubN_lt (S : Set (Fin NB)) (R : ℕ) (v : Fin NB) (w : ℕ) (hw : w ∈ SubN n B S R v) :
    w < nonisolatedSize n NB := by
  have hNB : NB ≤ nonisolatedSize n NB := by rw [noniso_eq]; omega
  rcases hw with ⟨y, _, rfl⟩ | ⟨y, _, _, a, _, haF, rfl⟩
  · omega
  · exact dE_lt n NB y.val a y.isLt haF
theorem SubN_proj (S : Set (Fin NB)) (R : ℕ) (v : Fin NB) (x : Fin (2 ^ bits n))
    (hw : x.val ∈ SubN n B S R v) : ∃ y ∈ LocalIso.Sub B S R v, baseProjection n NB x = some y := by
  rcases hw with ⟨y, hy, hxy⟩ | ⟨y, hy, _, a, ha0, haF, hxa⟩
  · refine ⟨y, hy, ?_⟩
    rw [proj_base n NB x (by rw [hxy]; exact y.isLt)]
    congr 1; exact Fin.ext hxy
  · exact ⟨y, hy, proj_dE n NB x y.val a y.isLt (by omega) haF hxa⟩
end Proj
end SignFreeOracle.Separation.ATT
namespace SignFreeOracle.Separation.ATT
open SignFreeOracle.Separation SignFreeOracle.Separation.LocalIso
theorem main_att : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))),
    0 < (selfSimilar n (Nat.sqrt n)).size ∧ 0 ∉ (selfSimilar n (Nat.sqrt n)).marked ∧
    ∃ (W : Set (Fin (2 ^ bits n))) (C : Finset (Fin NB × Fin NB))
      (ι : Fin NB × Fin NB → Fin (selfSimilar n (Nat.sqrt n)).size → Fin (2 ^ bits n))
      (par : Fin NB × Fin NB → Fin (2 ^ bits n)),
      C.card ≤ n * (seedClosure n NB B U).ncard ∧
      (∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ (yesGraph n NB B).Adj x y) ∧
      (∀ x ∈ W, x ∉ boundary n NB B U) ∧
      (∀ x ∈ W, ∀ y, (yesGraph n NB B).Adj x y → y ∈ W ∨ y ∈ boundary n NB B U) ∧
      (∀ x ∈ boundary n NB B U, ∃ c ∈ C, ∃ i : Fin (selfSimilar n (Nat.sqrt n)).size,
        i.val ∈ (selfSimilar n (Nat.sqrt n)).marked ∧ x = ι c i) ∧
      ∀ c ∈ C, Function.Injective (ι c) ∧
        (∀ i, ι c i ∉ U) ∧
        (∀ i, ∃ y, (yesGraph n NB B).Adj (ι c i) y) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val ≠ 0 →
          i.val ∉ (selfSimilar n (Nat.sqrt n)).marked → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val = 0 → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            y = par c ∨ ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i, par c ≠ ι c i) ∧
        (∀ x ∈ W, (∀ i, x ≠ ι c i) → ∀ i, (yesGraph n NB B).Adj x (ι c i) → i.val = 0) := by
  classical
  obtain ⟨n₁, h39⟩ := lemma_3_9
  refine ⟨max n₁ 4, ?_⟩
  intro n hn hadm NB B hB U
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hniso : nonisolatedSize n NB ≤ 2 ^ bits n :=
    (h39 n (le_trans (le_max_left _ _) hn) hadm NB B hB).1
  obtain ⟨hconn, hreg, -, -, hgirth⟩ := hB
  have hss : Nat.sqrt n * Nat.sqrt n = n := hadm.2.1
  have hs1 : 1 ≤ Nat.sqrt n := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h | h
    · rw [h] at hss; omega
    · exact h
  have hT := ss_top n hs1 hss
  rw [hT]
  set R := depth n (Nat.sqrt n) with hRdef
  have hRr : (R : ℝ) = (Nat.sqrt n : ℝ) * 10 * n * Real.sqrt n * logN n := hadm.2.2.1 _ hs1 le_rfl
  have hsn2 : (Nat.sqrt n : ℝ) * Nat.sqrt n = n := by exact_mod_cast hss
  have hsqr : Real.sqrt n = (Nat.sqrt n : ℝ) := by
    rw [← hsn2]; exact Real.sqrt_mul_self (by positivity)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hL : 1 ≤ logN n := by
    unfold logN
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hsn : (1 : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hs1
  have hR_eq : (R : ℝ) = 10 * (n : ℝ) ^ 2 * logN n := by
    rw [hRr, hsqr]
    calc (Nat.sqrt n : ℝ) * 10 * n * Nat.sqrt n * logN n
        = 10 * n * ((Nat.sqrt n : ℝ) * Nat.sqrt n) * logN n := by ring
      _ = _ := by rw [hsn2]; ring
  have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 * logN n := by nlinarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := by rw [hR_eq]; nlinarith
    exact_mod_cast this
  have hgR : ((2 * R + 3 : ℕ) : ℝ) < 100 * (n : ℝ) ^ 2 * Real.sqrt n * logN n := by
    push_cast
    rw [hR_eq, hsqr]
    have h1 : 100 * (n : ℝ) ^ 2 * (Nat.sqrt n) * logN n ≥ 100 * (n : ℝ) ^ 2 * logN n := by
      have := mul_le_mul_of_nonneg_left hsn (by positivity : (0 : ℝ) ≤ 100 * (n : ℝ) ^ 2 * logN n)
      nlinarith
    nlinarith
  have hT1 := (LocalExpl.pd_wf (n - 1) (decs n) (decs_wf n) R).1
  have h0m : 0 ∉ (perfectDecorated (n - 1) (decs n) R).marked := by
    obtain ⟨R', hR'⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    rw [hR', pd_succ, marks_rep _ _ _ (decs_marks n)]
    rintro ⟨j, _, mm, _, h⟩; omega
  refine ⟨by omega, h0m, ?_⟩
  set S := seedClosure n NB B U with hSdef
  have hSpc : PathClosed B (2 * R + 3) S := closure_pc B _ _
  have hseed : ∀ x ∈ U, ∀ u, baseProjection n NB x = some u → u ∈ S :=
    fun x hx u hu => closure_sub B _ _ ⟨x, hx, hu⟩
  have hNBn : NB ≤ nonisolatedSize n NB := by rw [noniso_eq]; omega
  have hNB2 : NB ≤ 2 ^ bits n := le_trans hNBn hniso
  have hyiso : ∀ x : Fin (2 ^ bits n), baseProjection n NB x = none →
      ∀ y, ¬ (yesGraph n NB B).Adj x y := fun x hp y hy =>
    yn_iso n NB B x.val y.val (proj_none n NB x hp) ((yes_adj_iff n NB B x y).mp hy)
  rcases S.eq_empty_or_nonempty with hSe | ⟨s0, hs0⟩
  · refine ⟨∅, ∅, fun _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ => ⟨0, Nat.two_pow_pos _⟩,
      by simp, ?_, by simp, by simp, ?_, by simp⟩
    · intro x hx
      right
      cases hp : baseProjection n NB x with
      | none => exact hyiso x hp
      | some u =>
        have := hseed x hx u hp
        rw [hSe] at this; exact this.elim
    · intro x hx
      exfalso
      obtain ⟨hxN, hxd⟩ := hx
      have hxd' : baseDistance n NB B S x = ((R + 1 : ℕ) : ℕ∞) := hxd
      rw [bd_some n NB B S x _ (proj_base n NB x hxN)] at hxd'
      have htop : dS B S ⟨x.val, hxN⟩ = ⊤ := by
        unfold dS
        rw [iInf_eq_top]
        intro u
        have h' := (Set.ext_iff.mp hSe u.val).mp u.2
        simp at h'
      rw [htop] at hxd'
      have hne : ((R + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.coe_ne_top _
      push_cast at hne
      exact hne hxd'.symm
  · have hfin : ∀ y, dS B S y ≠ ⊤ := by
      intro y
      have h1 := dS_le B S (x := y) hs0
      have h2 : B.edist s0 y ≠ ⊤ :=
        SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn.preconnected s0 y)
      exact ne_top_of_le_ne_top h2 h1
    have hcopy : ∀ c : Fin NB × Fin NB, c.1 ∈ S → c.2 ∉ S → B.Adj c.1 c.2 →
        dn B S c.2 = 1 ∧ par B S c.2 = c.1 := by
      intro c h1 h2 h3
      have hu0 : dn B S c.1 = 0 := (dn_zero_iff B S hfin c.1).mpr h1
      have hv : dn B S c.2 ≤ 1 := by have := dn_adj B S hfin h3; omega
      have hv0 : dn B S c.2 ≠ 0 := fun h => h2 ((dn_zero_iff B S hfin c.2).mp h)
      have hv1 : dn B S c.2 = 1 := by omega
      exact ⟨hv1, (par_unique B S R hSpc _ hgirth hgR hfin (by omega) h3.symm (by omega)).symm⟩
    have hlt2 : ∀ v w, w ∈ SubN n B S R v → w < 2 ^ bits n := fun v w hw =>
      lt_of_lt_of_le (SubN_lt n NB B S R v w hw) hniso
    obtain ⟨ι, hι⟩ : ∃ ι : Fin NB × Fin NB → Fin (perfectDecorated (n - 1) (decs n) R).size →
        Fin (2 ^ bits n), ∀ c, c.1 ∈ S → c.2 ∉ S → B.Adj c.1 c.2 →
          ∀ i, (ι c i).val = Psi n B S (n - 1) (decs n) R c.2 i.val := by
      refine ⟨fun c i => if h : Psi n B S (n - 1) (decs n) R c.2 i.val < 2 ^ bits n then ⟨_, h⟩
        else ⟨0, Nat.two_pow_pos _⟩, ?_⟩
      intro c h1 h2 h3 i
      obtain ⟨hv, _⟩ := hcopy c h1 h2 h3
      obtain ⟨_, hIm, _⟩ := copy_facts n B S R hSpc _ hgirth hgR hfin hreg hv hR1
      have hlt := hlt2 _ _ (hIm i.val i.isLt)
      simp only [dif_pos hlt]
    obtain ⟨pr, hpr⟩ : ∃ pr : Fin NB × Fin NB → Fin (2 ^ bits n), ∀ c, (pr c).val = c.1.val :=
      ⟨fun c => ⟨c.1.val, lt_of_lt_of_le c.1.isLt hNB2⟩, fun c => rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin NB × Fin NB), ∀ c, c ∈ C ↔ c.1 ∈ S ∧ c.2 ∉ S ∧ B.Adj c.1 c.2 :=
      ⟨Finset.univ.filter (fun c : Fin NB × Fin NB => c.1 ∈ S ∧ c.2 ∉ S ∧ B.Adj c.1 c.2),
        fun c => by simp⟩
    obtain ⟨W, hW⟩ : ∃ W : Set (Fin (2 ^ bits n)), ∀ x, x ∈ W ↔ baseDistance n NB B S x ≤ (R : ℕ∞) :=
      ⟨{x | baseDistance n NB B S x ≤ (R : ℕ∞)}, fun x => Iff.rfl⟩
    refine ⟨W, C, ι, pr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have himg : C.image Prod.fst ⊆ S.toFinset := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨c, hc, rfl⟩ := hu
        rw [Set.mem_toFinset]; exact ((hC c).mp hc).1
      have hfib : ∀ u ∈ C.image Prod.fst, (C.filter (fun c => c.1 = u)).card ≤ n := by
        intro u _
        calc (C.filter (fun c => c.1 = u)).card ≤ (Finset.univ.filter (fun w => B.Adj u w)).card := by
              apply Finset.card_le_card_of_injOn (fun c => c.2)
              · intro c hc
                simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc ⊢
                obtain ⟨hc1, hc2⟩ := hc
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hc2]; exact ((hC c).mp hc1).2.2
              · intro c1 hc1 c2 hc2 h
                simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc1 hc2
                exact Prod.ext (by rw [hc1.2, hc2.2]) h
          _ = n := by
              rw [← hreg u, Nat.card_eq_fintype_card, Fintype.card_subtype]
      calc C.card ≤ n * (C.image Prod.fst).card := Finset.card_le_mul_card_image C n hfib
        _ ≤ n * S.toFinset.card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)
        _ = n * S.ncard := by rw [Set.ncard_eq_toFinset_card']
    ·
      intro x hx
      cases hp : baseProjection n NB x with
      | none => right; exact hyiso x hp
      | some u =>
        left
        rw [hW, bd_some n NB B S x u hp, (dS_zero_iff B S u).mpr (hseed x hx u hp)]
        simp
    ·
      intro x hx hb
      have hb2 : baseDistance n NB B S x = ((R + 1 : ℕ) : ℕ∞) := hb.2
      rw [hW, hb2] at hx
      norm_cast at hx
      omega
    ·
      intro x hx y hy
      rw [hW] at hx
      have hyn := (yes_adj_iff n NB B x y).mp hy
      cases hp : baseProjection n NB x with
      | none => exact absurd hy (hyiso x hp y)
      | some w =>
        rw [bd_some n NB B S x w hp, dS_eq B S hfin w] at hx
        have hwR : dn B S w ≤ R := by exact_mod_cast hx
        have hWw : ∀ z : Fin (2 ^ bits n), baseProjection n NB z = some w → z ∈ W := by
          intro z hz
          rw [hW, bd_some n NB B S z w hz, dS_eq B S hfin w]; exact_mod_cast hwR
        obtain ⟨_, hxw | ⟨a, ha1, haF, hxa⟩⟩ := proj_some n NB x w hp
        · rw [hxw] at hyn
          rcases yn_base_nbr n NB B w.val w.isLt y.val hyn with ⟨hyN, hadj⟩ | ⟨b, hb0, hbF, hyb⟩
          · have hdz := dn_adj B S hfin (x := w) (y := ⟨y.val, hyN⟩) hadj
            have hpy := proj_base n NB y hyN
            by_cases hle : dn B S ⟨y.val, hyN⟩ ≤ R
            · left
              rw [hW, bd_some n NB B S y _ hpy, dS_eq B S hfin]; exact_mod_cast hle
            · right
              refine ⟨hyN, ?_⟩
              show baseDistance n NB B S y = ((R + 1 : ℕ) : ℕ∞)
              rw [bd_some n NB B S y _ hpy, dS_eq B S hfin]
              norm_cast; omega
          · left
            exact hWw y (proj_dE n NB y w.val b w.isLt (by omega) hbF hyb)
        · rw [hxa] at hyn
          obtain ⟨b, hbF, hyb⟩ := yn_deco_local n NB B w.val w.isLt a (by omega) haF y.val hyn
          left
          by_cases hb0 : b = 0
          · subst hb0
            rw [dE_zero (n := n) (NB := NB) 0 w.val] at hyb
            apply hWw
            rw [proj_base n NB y (by rw [hyb]; exact w.isLt)]
            congr 1; exact Fin.ext hyb
          · exact hWw y (proj_dE n NB y w.val b w.isLt (by omega) hbF hyb)
    ·
      intro x hx
      obtain ⟨hxN, hxd⟩ := hx
      have hxd' : baseDistance n NB B S x = ((R + 1 : ℕ) : ℕ∞) := hxd
      rw [bd_some n NB B S x ⟨x.val, hxN⟩ (proj_base n NB x hxN), dS_eq B S hfin] at hxd'
      have hy : dn B S ⟨x.val, hxN⟩ = R + 1 := by exact_mod_cast hxd'
      have hv : dn B S ((par B S)^[R] ⟨x.val, hxN⟩) = 1 := by
        rw [dn_iter B S hfin _ R (by omega)]; omega
      have hpv := par_spec B S hfin (y := (par B S)^[R] ⟨x.val, hxN⟩) (by omega)
      have hu0 : par B S ((par B S)^[R] ⟨x.val, hxN⟩) ∈ S :=
        (dn_zero_iff B S hfin _).mp (by omega)
      have hvS : (par B S)^[R] ⟨x.val, hxN⟩ ∉ S := by
        intro h
        rw [(dn_zero_iff B S hfin _).mpr h] at hv; omega
      have hcC := (hC (par B S ((par B S)^[R] ⟨x.val, hxN⟩), (par B S)^[R] ⟨x.val, hxN⟩)).mpr
        ⟨hu0, hvS, hpv.1.symm⟩
      have hyS : (⟨x.val, hxN⟩ : Fin NB) ∈ LocalIso.Sub B S R ((par B S)^[R] ⟨x.val, hxN⟩) := by
        refine ⟨by omega, by omega, ?_⟩
        rw [hy, hv]; simp
      obtain ⟨_, _, hSur, -⟩ := copy_facts n B S R hSpc _ hgirth hgR hfin hreg hv hR1
      obtain ⟨a, ha, hae⟩ := hSur x.val (Or.inl ⟨_, hyS, rfl⟩)
      have hm : a ∈ (perfectDecorated (n - 1) (decs n) R).marked := by
        rw [psi_marks n B S R hSpc _ hgirth hgR hfin hreg R ((par B S)^[R] ⟨x.val, hxN⟩) le_rfl (by omega) a ha]
        have h' : Psi n B S (n - 1) (decs n) R ((par B S)^[R] ⟨x.val, hxN⟩) a < NB := by
          rw [hae]; exact hxN
        refine ⟨h', ?_⟩
        have : (⟨_, h'⟩ : Fin NB) = ⟨x.val, hxN⟩ := Fin.ext hae
        rw [this]; exact hy
      refine ⟨_, hcC, ⟨a, ha⟩, hm, ?_⟩
      ext
      rw [hι _ hu0 hvS hpv.1.symm]
      exact hae.symm
    ·
      intro c hc
      obtain ⟨h1, h2, h3⟩ := (hC c).mp hc
      obtain ⟨hv, hpv⟩ := hcopy c h1 h2 h3
      obtain ⟨hE, hIm, hSur, h0, hnr, hroot, hlf, hleaf, hnb⟩ :=
        copy_facts n B S R hSpc _ hgirth hgR hfin hreg hv hR1
      have hιc := hι c h1 h2 h3
      have hadjlt : ∀ a d, (YN n NB B).Adj a d → d < 2 ^ bits n := by
        intro a d h
        by_contra hd
        exact yn_iso n NB B d a (by omega) h.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j h
        have := congrArg Fin.val h
        rw [hιc, hιc] at this
        exact Fin.ext (hE.inj _ _ i.isLt j.isLt this)
      · intro i hiU
        obtain ⟨y, hyS, hp⟩ := SubN_proj n NB B S R c.2 (ι c i) (by rw [hιc]; exact hIm _ i.isLt)
        have hyS0 := hseed _ hiU y hp
        have := (dn_zero_iff B S hfin y).mpr hyS0
        obtain ⟨hh, _, _⟩ := hyS
        omega
      · intro i
        obtain ⟨d, hd⟩ := hnb i.val i.isLt
        refine ⟨⟨d, hadjlt _ _ hd⟩, (yes_adj_iff n NB B _ _).mpr ?_⟩
        rw [hιc]; exact hd
      · intro i hi0 him y
        rw [yes_adj_iff, hιc, hnr i.val i.isLt hi0 him y.val]
        constructor
        · rintro ⟨b, hb, htab, hyb⟩
          refine ⟨⟨b, hb⟩, (treeGraph_adj _ _ _).mpr htab, Fin.ext ?_⟩
          rw [hιc]; exact hyb
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.val, j.isLt, (treeGraph_adj _ _ _).mp hj, by rw [hιc]⟩
      · intro i hi0 y
        rw [yes_adj_iff, hιc, hi0, h0, hroot y.val]
        constructor
        · rintro (h | ⟨b, hb, htab, hyb⟩)
          · left; apply Fin.ext; rw [hpr, h, hpv]
          · right
            refine ⟨⟨b, hb⟩, (treeGraph_adj _ _ _).mpr (by rw [hi0]; exact htab), Fin.ext ?_⟩
            rw [hιc]; exact hyb
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · left; rw [hpr, hpv]
          · right
            have := (treeGraph_adj _ _ _).mp hj
            rw [hi0] at this
            exact ⟨j.val, j.isLt, this, by rw [hιc]⟩
      · intro i h
        have := congrArg Fin.val h
        rw [hpr, hιc] at this
        have hm := hIm i.val i.isLt
        rw [← this] at hm
        rcases hm with ⟨y, hyS, hyv⟩ | ⟨y, _, _, a, ha0, _, hya⟩
        · have : y = c.1 := Fin.ext hyv.symm
          obtain ⟨hh, _, _⟩ := hyS
          rw [this, (dn_zero_iff B S hfin c.1).mpr h1] at hh; omega
        · have := dE_ge (NB := NB) (forestSize n) y.val a ha0
          have := c.1.isLt
          omega
      · intro x hx hxne i hadj
        by_contra hi0
        have hyn := (yes_adj_iff n NB B _ _).mp hadj
        rw [hιc] at hyn
        by_cases him : i.val ∈ (perfectDecorated (n - 1) (decs n) R).marked
        · obtain ⟨hyN, hyd⟩ := hleaf i.val i.isLt him
          rw [hW] at hx
          cases hp : baseProjection n NB x with
          | none => rw [bd_none n NB B S x hp] at hx; simp at hx
          | some w =>
            rw [bd_some n NB B S x w hp, dS_eq B S hfin w] at hx
            have hwR : dn B S w ≤ R := by exact_mod_cast hx
            obtain ⟨_, hxw | ⟨a, ha1, haF, hxa⟩⟩ := proj_some n NB x w hp
            · have hxN : x.val < NB := by rw [hxw]; exact w.isLt
              have hww : (⟨x.val, hxN⟩ : Fin NB) = w := Fin.ext hxw
              obtain ⟨b, hb, hxb⟩ := hlf i.val i.isLt him x.val hyn ⟨hxN, by rw [hww]; exact hwR⟩
              exact hxne ⟨b, hb⟩ (Fin.ext (by rw [hιc]; exact hxb))
            · rw [hxa] at hyn
              obtain ⟨b, hbF, hyb⟩ := yn_deco_local n NB B w.val w.isLt a (by omega) haF _ hyn
              by_cases hb0 : b = 0
              · subst hb0
                rw [dE_zero (n := n) (NB := NB) 0 w.val] at hyb
                have : (⟨_, hyN⟩ : Fin NB) = w := Fin.ext hyb
                rw [this] at hyd; omega
              · have := dE_ge (NB := NB) (forestSize n) w.val b hb0
                omega
        · obtain ⟨b, hb, _, hxb⟩ := (hnr i.val i.isLt hi0 him x.val).mp hyn.symm
          exact hxne ⟨b, hb⟩ (Fin.ext (by rw [hιc]; exact hxb))
end SignFreeOracle.Separation.ATT

open SignFreeOracle.Separation

theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))),
    0 < (selfSimilar n (Nat.sqrt n)).size ∧ 0 ∉ (selfSimilar n (Nat.sqrt n)).marked ∧
    ∃ (W : Set (Fin (2 ^ bits n))) (C : Finset (Fin NB × Fin NB))
      (ι : Fin NB × Fin NB → Fin (selfSimilar n (Nat.sqrt n)).size → Fin (2 ^ bits n))
      (par : Fin NB × Fin NB → Fin (2 ^ bits n)),
      C.card ≤ n * (seedClosure n NB B U).ncard ∧
      (∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ (yesGraph n NB B).Adj x y) ∧
      (∀ x ∈ W, x ∉ boundary n NB B U) ∧
      (∀ x ∈ W, ∀ y, (yesGraph n NB B).Adj x y → y ∈ W ∨ y ∈ boundary n NB B U) ∧
      (∀ x ∈ boundary n NB B U, ∃ c ∈ C, ∃ i : Fin (selfSimilar n (Nat.sqrt n)).size,
        i.val ∈ (selfSimilar n (Nat.sqrt n)).marked ∧ x = ι c i) ∧
      ∀ c ∈ C, Function.Injective (ι c) ∧
        (∀ i, ι c i ∉ U) ∧
        (∀ i, ∃ y, (yesGraph n NB B).Adj (ι c i) y) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val ≠ 0 →
          i.val ∉ (selfSimilar n (Nat.sqrt n)).marked → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val = 0 → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            y = par c ∨ ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i, par c ≠ ι c i) ∧
        (∀ x ∈ W, (∀ i, x ≠ ι c i) → ∀ i, (yesGraph n NB B).Adj x (ι c i) → i.val = 0) := SignFreeOracle.Separation.ATT.main_att
