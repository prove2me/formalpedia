-- Prove2me | solution 1 for SignFreeOracle.Separation.ExplicitBase.baseGraph_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:25:23.728798+00:00
-- url     : https://prove2.me/submissions/834a56f3-966b-4b9d-82fb-32b153908768

import Definitions.hex_db.hex_44.Def_SignFreeOracle_Separation_ExplicitBase
import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace BaseES

open SimpleGraph

variable {V : Type}

def Gir (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ u v, G.Adj u v → (g : ℕ∞) ≤ (G.deleteEdges {s(u, v)}).edist u v + 1

lemma gir_mono {G H : SimpleGraph V} {g : ℕ} (hG : Gir G g) (hle : H ≤ G) : Gir H g := by
  intro u v huv
  refine (hG u v (hle huv)).trans ?_
  gcongr

lemma gir_bot (g : ℕ) : Gir (⊥ : SimpleGraph V) g := by
  intro u v h; exact absurd h (by simp)

lemma min3_add_one (A B C : ℕ∞) : min A (min B C) + 1 = min (A + 1) (min (B + 1) (C + 1)) := by
  rw [min_add_add_right, min_add_add_right]

lemma edist_sup_edge (H : SimpleGraph V) (x y s t : V) :
    min (H.edist s t) (min (H.edist s x + 1 + H.edist y t) (H.edist s y + 1 + H.edist x t))
      ≤ (H ⊔ edge x y).edist s t := by
  set f : V → ℕ∞ := fun s =>
    min (H.edist s t) (min (H.edist s x + 1 + H.edist y t) (H.edist s y + 1 + H.edist x t)) with hf
  have step : ∀ a b, (H ⊔ edge x y).Adj a b → f a ≤ f b + 1 := by
    intro a b h
    simp only [hf]
    rw [min3_add_one]
    rw [sup_adj, edge_adj] at h
    rcases h with h | ⟨h, -⟩
    · have tri : ∀ z, H.edist a z ≤ H.edist b z + 1 := by
        intro z
        calc H.edist a z ≤ H.edist a b + H.edist b z := SimpleGraph.edist_triangle
          _ = H.edist b z + 1 := by rw [(edist_eq_one_iff_adj).2 h, add_comm]
      refine min_le_min (tri t) (min_le_min ?_ ?_)
      · calc H.edist a x + 1 + H.edist y t ≤ (H.edist b x + 1) + 1 + H.edist y t := by
              gcongr; exact tri x
          _ = H.edist b x + 1 + H.edist y t + 1 := by ring
      · calc H.edist a y + 1 + H.edist x t ≤ (H.edist b y + 1) + 1 + H.edist x t := by
              gcongr; exact tri y
          _ = H.edist b y + 1 + H.edist x t + 1 := by ring
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      ·
        simp only [SimpleGraph.edist_self, zero_add]
        refine le_min ?_ (le_min ?_ ?_)
        · exact min_le_of_right_le (min_le_of_left_le (by rw [add_comm]))
        · refine min_le_of_right_le (min_le_of_left_le ?_)
          calc 1 + H.edist b t ≤ H.edist b a + (1 + H.edist b t) := le_add_self
            _ ≤ H.edist b a + 1 + H.edist b t + 1 := by
              rw [← add_assoc]; exact le_self_add
        · exact min_le_of_left_le (le_add_self.trans le_self_add)
      ·
        simp only [SimpleGraph.edist_self, zero_add]
        refine le_min ?_ (le_min ?_ ?_)
        · refine min_le_of_right_le (min_le_of_right_le ?_)
          rw [add_comm]
        · exact min_le_of_left_le (le_add_self.trans le_self_add)
        · refine min_le_of_right_le (min_le_of_right_le ?_)
          calc 1 + H.edist b t ≤ H.edist b a + (1 + H.edist b t) := le_add_self
            _ ≤ H.edist b a + 1 + H.edist b t + 1 := by
              rw [← add_assoc]; exact le_self_add
  have key : ∀ (n : ℕ) (s : V) (p : (H ⊔ edge x y).Walk s t), p.length = n → f s ≤ p.length := by
    intro n
    induction n with
    | zero =>
      intro s p hp
      cases p with
      | nil => simp [hf, SimpleGraph.edist_self]
      | cons h q => simp at hp
    | succ n ih =>
      intro s p hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        rw [Walk.length_cons] at hp ⊢
        rw [Nat.cast_add, Nat.cast_one]
        exact (step _ _ h).trans (by gcongr; exact ih _ q (by omega))
  by_cases hr : (H ⊔ edge x y).Reachable s t
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]; exact key _ s p rfl
  · rw [edist_eq_top_of_not_reachable hr]; exact le_top

lemma transfer_del {G : SimpleGraph V} {S : Set (Sym2 V)} {a b : V} (p : G.Walk a b)
    (hp : ∀ e ∈ p.edges, e ∉ S) :
    ∃ q : (G.deleteEdges S).Walk a b, q.length = p.length ∧ q.support = p.support ∧
      q.edges = p.edges := by
  refine ⟨p.transfer _ ?_, Walk.length_transfer _ _, Walk.support_transfer _ _,
    Walk.edges_transfer _ _⟩
  intro e he
  rw [edgeSet_deleteEdges]
  exact ⟨p.edges_subset_edgeSet he, hp e he⟩

lemma gir_add_edge {G : SimpleGraph V} {g : ℕ} (hG : Gir G g) {x y : V} (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) (hd : (g : ℕ∞) ≤ G.edist x y + 1) : Gir (G ⊔ edge x y) g := by
  intro u v huv
  by_cases he : s(u, v) = s(x, y)
  · have hle : (G ⊔ edge x y).deleteEdges {s(u, v)} ≤ G := by
      intro a b hab
      rw [deleteEdges_adj, sup_adj, edge_adj] at hab
      rcases hab with ⟨h | ⟨h, -⟩, hne⟩
      · exact h
      · exfalso; apply hne; rw [he]; simp only [Set.mem_singleton_iff]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    refine le_trans ?_ (add_le_add_left (edist_anti hle) 1)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · rw [SimpleGraph.edist_comm]; exact hd
  · have hGuv : G.Adj u v := by
      rw [sup_adj, edge_adj] at huv
      rcases huv with h | ⟨h, -⟩
      · exact h
      · exfalso; apply he
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    set H := G.deleteEdges {s(u, v)} with hH
    have hle : (G ⊔ edge x y).deleteEdges {s(u, v)} ≤ H ⊔ edge x y := by
      intro a b hab
      rw [deleteEdges_adj, sup_adj] at hab
      rw [sup_adj, hH, deleteEdges_adj]
      rcases hab with ⟨h | h, hne⟩
      · exact Or.inl ⟨h, hne⟩
      · exact Or.inr h
    have hHG : H ≤ G := deleteEdges_le _
    have m1 := edist_sup_edge H x y u v
    have m2 := edist_anti hle (u := u) (v := v)
    refine le_trans ?_ (add_le_add_left (m1.trans m2) 1)
    rw [min3_add_one]
    have a1 : ∀ z w, G.edist z w ≤ H.edist z w := fun z w => edist_anti hHG
    have e1 : G.edist u v = 1 := (edist_eq_one_iff_adj).2 hGuv
    refine le_min (hG u v hGuv) (le_min ?_ ?_)
    · refine hd.trans ?_
      gcongr
      calc G.edist x y ≤ G.edist x u + G.edist u y := SimpleGraph.edist_triangle
        _ ≤ G.edist x u + (G.edist u v + G.edist v y) := by gcongr; exact SimpleGraph.edist_triangle
        _ = G.edist u x + 1 + G.edist y v := by
          rw [e1, SimpleGraph.edist_comm (u := x), SimpleGraph.edist_comm (u := v)]; ring
        _ ≤ H.edist u x + 1 + H.edist y v := by gcongr <;> exact a1 _ _
    · refine hd.trans ?_
      gcongr
      calc G.edist x y ≤ G.edist x v + G.edist v y := SimpleGraph.edist_triangle
        _ ≤ G.edist x v + (G.edist v u + G.edist u y) := by gcongr; exact SimpleGraph.edist_triangle
        _ = G.edist u y + 1 + G.edist x v := by
          rw [SimpleGraph.edist_comm (u := v), e1]; ring
        _ ≤ H.edist u y + 1 + H.edist x v := by gcongr <;> exact a1 _ _

lemma gir_cycle {G : SimpleGraph V} {g : ℕ} (hG : Gir G g) (v : V) (p : G.Walk v v)
    (hp : p.IsCycle) : g ≤ p.length := by
  cases p with
  | nil => exact absurd hp Walk.not_isCycle_nil
  | @cons _ w _ h q =>
    rw [Walk.cons_isCycle_iff] at hp
    obtain ⟨q', hq', -, -⟩ := transfer_del (S := {s(v, w)}) q (by
      intro e he; simp only [Set.mem_singleton_iff]; rintro rfl; exact hp.2 he)
    have h1 := hG v w h
    have h2 : (G.deleteEdges {s(v, w)}).edist v w ≤ q.length := by
      rw [SimpleGraph.edist_comm, ← hq']; exact edist_le q'
    have : (g : ℕ∞) ≤ ((q.length + 1 : ℕ) : ℕ∞) := by
      push_cast; exact h1.trans (by gcongr)
    rw [Walk.length_cons]; exact_mod_cast this

section Fin
variable [Fintype V]

noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => G.Adj v u)

lemma mem_nb {G : SimpleGraph V} {v u : V} : u ∈ nb G v ↔ G.Adj v u := by
  unfold nb; simp

noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := (nb G v).card

lemma dg_eq_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = dg G v := by
  rw [← card_neighborFinset_eq_degree, dg]
  congr 1; ext u; rw [mem_neighborFinset, mem_nb]

lemma dg_eq_natCard (G : SimpleGraph V) (v : V) : dg G v = Nat.card {u // G.Adj v u} := by
  classical
  rw [← dg_eq_degree G v, ← card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  rfl

noncomputable def ec (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

lemma sum_dg (G : SimpleGraph V) : ∑ v, dg G v = 2 * ec G := by
  classical
  rw [ec, Nat.card_eq_fintype_card, ← edgeFinset_card, ← sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl (fun v _ => (dg_eq_degree G v).symm)

lemma ball_card (G : SimpleGraph V) (d : ℕ) (hdeg : ∀ v, dg G v ≤ d) (u : V) (r : ℕ) :
    (Finset.univ.filter (fun w => G.edist u w ≤ r)).card ≤ (d + 1) ^ r := by
  classical
  induction r with
  | zero =>
    rw [pow_zero]
    refine (Finset.card_le_card (t := {u}) ?_).trans (by simp)
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff] at hw
    simp [hw]
  | succ r ih =>
    have hsub : Finset.univ.filter (fun w => G.edist u w ≤ (r + 1 : ℕ)) ⊆
        (Finset.univ.filter (fun w => G.edist u w ≤ r)).biUnion
          (fun w => insert w (nb G w)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hne : G.edist w u ≠ ⊤ := by
        rw [SimpleGraph.edist_comm]; exact ne_top_of_le_ne_top (by simp) hw
      obtain ⟨p, hp⟩ := (reachable_of_edist_ne_top hne).exists_walk_length_eq_edist
      rw [Finset.mem_biUnion]
      cases p with
      | nil =>
        refine ⟨u, by simp [SimpleGraph.edist_self], by simp⟩
      | @cons _ w' _ h q =>
        refine ⟨w', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [SimpleGraph.edist_comm] at hp
          rw [← hp, Walk.length_cons] at hw
          have hw3 : q.length + 1 ≤ r + 1 := by exact_mod_cast hw
          have hw2 : q.length ≤ r := by omega
          rw [SimpleGraph.edist_comm]
          exact (edist_le q).trans (by exact_mod_cast hw2)
        · simp [mem_nb, h.symm]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => d + 1) ?_).trans ?_
    · intro w _
      exact (Finset.card_insert_le _ _).trans (by have := hdeg w; rw [dg] at this; omega)
    · rw [Finset.sum_const, smul_eq_mul, pow_succ]
      exact Nat.mul_le_mul_right _ ih
lemma exists_nonbridge (G : SimpleGraph V)
    (h2 : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) (x : V) :
    ∃ z z2, G.Adj z z2 ∧ ∃ W : G.Walk z z2, s(z, z2) ∉ W.edges ∧
      ∀ w ∈ W.support, G.Reachable x w := by
  classical
  let P : ℕ → Prop := fun k => ∃ z, ∃ p : G.Walk z x, p.IsPath ∧ p.length = k
  have hP0 : P 0 := ⟨x, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hbd : ∀ k, P k → k ≤ Fintype.card V := by
    rintro k ⟨z, p, hp, rfl⟩; exact hp.length_lt.le
  set m := Nat.findGreatest P (Fintype.card V) with hm
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ k, P k → k ≤ m := fun k hk => Nat.le_findGreatest (hbd k hk) hk
  obtain ⟨z, p, hp, hlen⟩ := hPm
  cases p with
  | nil =>
    obtain ⟨a, b, -, ha, -⟩ := h2 x
    have : P 1 := ⟨a, Walk.cons ha.symm Walk.nil, by
      rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [ha.ne.symm]⟩, rfl⟩
    have := hmax 1 this
    simp at hlen; omega
  | @cons _ z1 _ h q =>
    obtain ⟨a, b, hab, ha, hb⟩ := h2 z
    obtain ⟨z2, hz2, hz21⟩ : ∃ z2, G.Adj z z2 ∧ z2 ≠ z1 := by
      by_cases haz : a = z1
      · exact ⟨b, hb, fun h => hab (haz.trans h.symm)⟩
      · exact ⟨a, ha, haz⟩
    have hpath := (Walk.cons_isPath_iff h q).1 hp
    have hmem : z2 ∈ q.support := by
      by_contra hnot
      have hns : z2 ∉ (Walk.cons h q).support := by
        rw [Walk.support_cons, List.mem_cons]; rintro (h' | h')
        · exact hz2.ne h'.symm
        · exact hnot h'
      have : P (m + 1) := ⟨z2, Walk.cons hz2.symm (Walk.cons h q), by
        rw [Walk.cons_isPath_iff]; exact ⟨hp, hns⟩, by rw [Walk.length_cons, hlen]⟩
      have := hmax _ this; omega
    refine ⟨z, z2, hz2, Walk.cons h (q.takeUntil z2 hmem), ?_, ?_⟩
    · rw [Walk.edges_cons, List.mem_cons]
      rintro (he | he)
      · rcases Sym2.eq_iff.1 he with ⟨-, h'⟩ | ⟨h', -⟩
        · exact hz21 h'
        · exact h.ne h'
      · have := Walk.fst_mem_support_of_mem_edges _ (q.edges_takeUntil_subset_edges hmem he)
        exact hpath.2 this
    · intro w hw
      have hw' : w ∈ (Walk.cons h q).support := by
        rw [Walk.support_cons] at hw ⊢
        rcases List.mem_cons.1 hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (q.support_takeUntil_subset_support hmem hw)
      exact (((Walk.cons h q).dropUntil w hw').reachable).symm

omit [Fintype V] in
lemma reach_transfer {G H : SimpleGraph V} (h : ∀ a b, G.Adj a b → H.Reachable a b) :
    ∀ a b, G.Reachable a b → H.Reachable a b := by
  rintro a b ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj q ih => exact (h _ _ hadj).trans ih

variable [DecidableEq V]

lemma deg_le_of_sub {G G' : SimpleGraph V} (v : V) (Rm T : Finset V)
    (hRm : Rm ⊆ nb G v)
    (hsub : nb G' v ⊆ (nb G v \ Rm) ∪ T) :
    dg G' v + Rm.card ≤ dg G v + T.card := by
  classical
  rw [dg, dg]
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hRm] at this
  have := Finset.card_le_card hRm
  omega

lemma deg_del_le (G : SimpleGraph V) (S : Set (Sym2 V)) (w : V) :
    dg (G.deleteEdges S) w ≤ dg G w := by
  classical
  have := deg_le_of_sub (G := G) (G' := G.deleteEdges S) w ∅ ∅ (by simp) (by
    intro x; simp only [mem_nb, deleteEdges_adj, Finset.sdiff_empty,
      Finset.union_empty]; exact fun h => h.1)
  simpa using this

lemma deg_del_edge (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    dg (G.deleteEdges {s(a, b)}) a + 1 ≤ dg G a := by
  classical
  have := deg_le_of_sub (G := G) (G' := G.deleteEdges {s(a, b)}) a {b} ∅
    (by simp [mem_nb, h]) (by
    intro x; simp only [mem_nb, deleteEdges_adj, Set.mem_singleton_iff,
      Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
    rintro ⟨h1, h2⟩; exact ⟨h1, by rintro rfl; exact h2 rfl⟩)
  simpa using this

lemma deg_del_edge' (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    dg (G.deleteEdges {s(a, b)}) b + 1 ≤ dg G b := by
  have := deg_del_edge G h.symm
  rwa [Sym2.eq_swap] at this

lemma deg_sup_edge (G : SimpleGraph V) (x y w : V) :
    dg (G ⊔ edge x y) w ≤ dg G w + if (w = x ∨ w = y) then 1 else 0 := by
  classical
  by_cases hw : w = x ∨ w = y
  · rw [if_pos hw]
    rcases hw with rfl | rfl
    · have := deg_le_of_sub (G := G) (G' := G ⊔ edge w y) w ∅ {y} (by simp) (by
        intro z; simp only [mem_nb, sup_adj, edge_adj, Finset.sdiff_empty,
          Finset.mem_union, Finset.mem_singleton]; tauto)
      simpa using this
    · have := deg_le_of_sub (G := G) (G' := G ⊔ edge x w) w ∅ {x} (by simp) (by
        intro z; simp only [mem_nb, sup_adj, edge_adj, Finset.sdiff_empty,
          Finset.mem_union, Finset.mem_singleton]; tauto)
      simpa using this
  · rw [if_neg hw]
    have := deg_le_of_sub (G := G) (G' := G ⊔ edge x y) w ∅ ∅ (by simp) (by
        intro z; simp only [mem_nb, sup_adj, edge_adj, Finset.sdiff_empty,
          Finset.union_empty]; push Not at hw; tauto)
    simpa using this

lemma card_edges_le {G G' : SimpleGraph V} (R A : Finset (Sym2 V))
    (hR : ∀ e ∈ R, e ∈ G.edgeSet)
    (hA : ∀ e ∈ A, e ∈ G'.edgeSet) (hAd : ∀ e ∈ A, e ∉ G.edgeSet)
    (hsub : ∀ e ∈ G.edgeSet, e ∉ R → e ∈ G'.edgeSet) :
    ec G + A.card ≤ ec G' + R.card := by
  classical
  rw [ec, ec, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← edgeFinset_card]
  have hR' : R ⊆ G.edgeFinset := fun e he => by rw [mem_edgeFinset]; exact hR e he
  have h1 : (G.edgeFinset \ R) ∪ A ⊆ G'.edgeFinset := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · rw [Finset.mem_sdiff, mem_edgeFinset] at he
      rw [mem_edgeFinset]; exact hsub e he.1 he.2
    · rw [mem_edgeFinset]; exact hA e he
  have hd : Disjoint (G.edgeFinset \ R) A := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_sdiff, mem_edgeFinset] at he
    exact hAd e he' he.1
  have := Finset.card_le_card h1
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hR'] at this
  have := Finset.card_le_card hR'
  omega

lemma ec_le (G : SimpleGraph V) : ec G ≤ Fintype.card (Sym2 V) := by
  classical
  rw [ec, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _

lemma far_tri {G : SimpleGraph V} {u v a : V} {K m : ℕ} (h1 : (K : ℕ∞) ≤ G.edist u a)
    (h2 : G.edist u v ≤ m) : ((K - m : ℕ) : ℕ∞) ≤ G.edist v a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have h3 := h1.trans (SimpleGraph.edist_triangle.trans (add_le_add h2 le_rfl))
  rw [← hj] at hlt h3
  norm_cast at hlt h3
  omega

lemma far_ne {G : SimpleGraph V} {x y : V} {k : ℕ} (h : (k : ℕ∞) ≤ G.edist x y) (hk : 1 ≤ k) :
    x ≠ y := by
  rintro rfl; rw [SimpleGraph.edist_self] at h; norm_cast at h; omega

lemma far_nadj {G : SimpleGraph V} {x y : V} {k : ℕ} (h : (k : ℕ∞) ≤ G.edist x y) (hk : 2 ≤ k) :
    ¬ G.Adj x y := fun hadj => by
  rw [(edist_eq_one_iff_adj).2 hadj] at h; norm_cast at h; omega

lemma far_gir {e : ℕ∞} {k g : ℕ} (h : (k : ℕ∞) ≤ e) (hk : g ≤ k + 1) : (g : ℕ∞) ≤ e + 1 :=
  le_trans (by exact_mod_cast hk : (g : ℕ∞) ≤ (k : ℕ∞) + 1) (by gcongr)

lemma switch_deg (G : SimpleGraph V) (d : ℕ) (hdeg : ∀ z, dg G z ≤ d) (u v a b : V)
    (hab : G.Adj a b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hu : dg G u + 1 ≤ d) (hv : dg G v + 1 ≤ d) (huv : u = v → dg G u + 2 ≤ d) :
    ∀ z, dg (((G.deleteEdges {s(a, b)}) ⊔ edge u a) ⊔ edge v b) z ≤ d := by
  intro z
  have e1 := deg_sup_edge (G.deleteEdges {s(a, b)} ⊔ edge u a) v b z
  have e2 := deg_sup_edge (G.deleteEdges {s(a, b)}) u a z
  have e3 := deg_del_le G {s(a, b)} z
  have hz := hdeg z
  by_cases hza : z = a
  · rw [hza] at e1 e2 e3 hz ⊢
    have e4 := deg_del_edge G hab
    rw [if_neg (by rintro (h | h); exact hva h.symm; exact hab.ne h)] at e1
    rw [if_pos (Or.inr rfl)] at e2
    omega
  by_cases hzb : z = b
  · rw [hzb] at e1 e2 e3 hz ⊢
    have e4 := deg_del_edge' G hab
    rw [if_pos (Or.inr rfl)] at e1
    rw [if_neg (by rintro (h | h); exact hub h.symm; exact hab.ne h.symm)] at e2
    omega
  by_cases hzu : z = u
  · rw [hzu] at e1 e2 e3 hz ⊢
    rw [if_pos (Or.inl rfl)] at e2
    by_cases hzv : u = v
    · rw [if_pos (Or.inl hzv)] at e1
      have := huv hzv
      omega
    · rw [if_neg (by rintro (h | h); exact hzv h; exact hub h)] at e1
      omega
  · rw [if_neg (by rintro (h | h); exact hzu h; exact hza h)] at e2
    by_cases hzv : z = v
    · rw [hzv] at e1 e2 e3 hz ⊢
      rw [if_pos (Or.inl rfl)] at e1
      omega
    · rw [if_neg (by rintro (h | h); exact hzv h; exact hzb h)] at e1
      omega

lemma merge_deg (G : SimpleGraph V) (d : ℕ) (hdeg : ∀ z, dg G z ≤ d) (a b c e : V)
    (hab : G.Adj a b) (hce : (G.deleteEdges {s(a, b)}).Adj c e) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) :
    ∀ z, dg ((((G.deleteEdges {s(a, b)}).deleteEdges {s(c, e)}) ⊔ edge a c) ⊔ edge b e) z ≤ d := by
  intro z
  have e1 := deg_sup_edge ((G.deleteEdges {s(a, b)}).deleteEdges {s(c, e)} ⊔ edge a c) b e z
  have e2 := deg_sup_edge ((G.deleteEdges {s(a, b)}).deleteEdges {s(c, e)}) a c z
  have e3 := deg_del_le (G.deleteEdges {s(a, b)}) {s(c, e)} z
  have e3' := deg_del_le G {s(a, b)} z
  have hz := hdeg z
  by_cases hza : z = a
  · rw [hza] at e1 e2 e3 e3' hz ⊢
    have e4 := deg_del_edge G hab
    rw [if_neg (by rintro (h | h); exact hab.ne h; exact hae h)] at e1
    rw [if_pos (Or.inl rfl)] at e2
    omega
  by_cases hzb : z = b
  · rw [hzb] at e1 e2 e3 e3' hz ⊢
    have e4 := deg_del_edge' G hab
    rw [if_pos (Or.inl rfl)] at e1
    rw [if_neg (by rintro (h | h); exact hab.ne h.symm; exact hbc h)] at e2
    omega
  by_cases hzc : z = c
  · rw [hzc] at e1 e2 e3 e3' hz ⊢
    have e4 := deg_del_edge (G.deleteEdges {s(a, b)}) hce
    rw [if_neg (by rintro (h | h); exact hbc h.symm; exact hce.ne h)] at e1
    rw [if_pos (Or.inr rfl)] at e2
    omega
  by_cases hze : z = e
  · rw [hze] at e1 e2 e3 e3' hz ⊢
    have e4 := deg_del_edge' (G.deleteEdges {s(a, b)}) hce
    rw [if_pos (Or.inr rfl)] at e1
    rw [if_neg (by rintro (h | h); exact hae h.symm; exact hce.ne h.symm)] at e2
    omega
  rw [if_neg (by rintro (h | h); exact hzb h; exact hze h)] at e1
  rw [if_neg (by rintro (h | h); exact hza h; exact hzc h)] at e2
  omega

end Fin

end BaseES
namespace BaseES
open SimpleGraph

theorem erdos_sachs {V : Type} [Fintype V] [DecidableEq V] (d g : ℕ) (hd : 2 ≤ d) (hg : 3 ≤ g)
    (hN : Even (Fintype.card V)) (hbig : (d + 1) ^ (2 * g) < Fintype.card V) (x0 : V) :
    ∃ G : SimpleGraph V, (∀ w, G.Reachable x0 w) ∧ (∀ v, dg G v = d) ∧ Gir G g := by
  classical
  set N := Fintype.card V with hNdef
  let Adm : SimpleGraph V → Prop := fun G => (∀ v, dg G v ≤ d) ∧ Gir G g
  let cc : SimpleGraph V → ℕ := fun G => (Finset.univ.filter (fun w => G.Reachable x0 w)).card
  let Φ : SimpleGraph V → ℕ := fun G => ec G * (N + 1) + cc G
  have hbotA : Adm ⊥ := by
    refine ⟨fun v => ?_, gir_bot g⟩
    have : nb (⊥ : SimpleGraph V) v = ∅ := by
      ext u; simp [mem_nb]
    simp [dg, this]
  obtain ⟨G, hGmem, hGmax⟩ := Finset.exists_max_image (Finset.univ.filter Adm) Φ
    ⟨⊥, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hbotA⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hGmem
  have hmax : ∀ G', Adm G' → Φ G' ≤ Φ G := fun G' hG' => hGmax G' (by simpa using hG')
  obtain ⟨hdegG, hgirG⟩ := hGmem
  have hccle : ∀ H : SimpleGraph V, cc H ≤ N := fun H => Finset.card_le_univ _
  have more : ∀ G', Adm G' → ec G + 1 ≤ ec G' → False := by
    intro G' hA hE
    have h1 := hmax G' hA
    have h2 := hccle G
    have h3 : (ec G + 1) * (N + 1) ≤ ec G' * (N + 1) := Nat.mul_le_mul_right _ hE
    simp only [Φ] at h1
    nlinarith
  have hclose : ∀ u w, dg G u < d → dg G w < d → u ≠ w →
      G.Adj u w ∨ G.edist u w + 1 < g := by
    intro u w hu hw huw
    by_contra hc
    push Not at hc
    obtain ⟨hn, hge⟩ := hc
    refine more (G ⊔ edge u w) ⟨fun z => ?_, gir_add_edge hgirG huw hn hge⟩ ?_
    · have e1 := deg_sup_edge G u w z
      have := hdegG z
      by_cases hz : z = u ∨ z = w
      · rw [if_pos hz] at e1
        rcases hz with rfl | rfl <;> omega
      · rw [if_neg hz] at e1; omega
    · have := card_edges_le (G := G) (G' := G ⊔ edge u w) ∅ {s(u, w)} (by simp)
        (by intro e he; simp only [Finset.mem_singleton] at he; subst he
            rw [mem_edgeSet, sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩)
        (by intro e he; simp only [Finset.mem_singleton] at he; subst he
            rw [mem_edgeSet]; exact hn)
        (by intro e he _; rw [edgeSet_sup]; exact Or.inl he)
      simpa using this
  have hreg : ∀ v, dg G v = d := by
    by_contra hne
    push Not at hne
    obtain ⟨v0, hv0⟩ := hne
    have hv0' : dg G v0 < d := lt_of_le_of_ne (hdegG v0) hv0
    obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v, dg G u < d ∧ dg G v < d ∧ (u = v → dg G u + 2 ≤ d) := by
      by_contra hpair
      push Not at hpair
      have hothers : ∀ w, w ≠ v0 → dg G w = d := by
        intro w hw
        by_contra hw'
        have hw'' : dg G w < d := lt_of_le_of_ne (hdegG w) hw'
        obtain ⟨h1, -⟩ := hpair v0 w hv0' hw''
        exact hw h1.symm
      have hv0d : dg G v0 + 1 = d := by
        obtain ⟨-, h2⟩ := hpair v0 v0 hv0' hv0'
        omega
      have hsum := sum_dg G
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)] at hsum
      rw [Finset.sum_congr rfl (fun w hw => hothers w (Finset.ne_of_mem_erase hw)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul] at hsum
      obtain ⟨k, hk⟩ := hN
      have hN1 : 1 ≤ N := by omega
      have h3 : (N - 1) * d + d = N * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
      rw [← hNdef] at hsum
      have h4 : N * d = 2 * (k * d) := by rw [hk]; ring
      omega
    have hcl : ∀ w, dg G w < d → G.edist u w ≤ ((g - 2 : ℕ) : ℕ∞) := by
      intro w hw
      by_cases huw : u = w
      · rw [huw, SimpleGraph.edist_self]; exact zero_le
      rcases hclose u w hu hw huw with h | h
      · rw [(edist_eq_one_iff_adj).2 h]; exact_mod_cast (by omega : 1 ≤ g - 2)
      · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (lt_of_le_of_lt le_self_add h))
        rw [← hj] at h ⊢
        norm_cast at h ⊢
        omega
    obtain ⟨a, ha⟩ : ∃ a, ¬ G.edist u a ≤ ((2 * g - 3 : ℕ) : ℕ∞) := by
      by_contra hall
      push Not at hall
      have hf : Finset.univ.filter (fun w => G.edist u w ≤ ((2 * g - 3 : ℕ) : ℕ∞)) = Finset.univ :=
        Finset.filter_true_of_mem (fun w _ => hall w)
      have hb := ball_card G d hdegG u (2 * g - 3)
      rw [hf, Finset.card_univ] at hb
      have : (d + 1) ^ (2 * g - 3) ≤ (d + 1) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ha' : ((2 * g - 2 : ℕ) : ℕ∞) ≤ G.edist u a := by
      rw [not_le] at ha
      have := Order.add_one_le_of_lt ha
      refine le_trans ?_ this
      exact_mod_cast (by omega : 2 * g - 2 ≤ 2 * g - 3 + 1)
    have hda : dg G a = d := by
      by_contra h
      have := hcl a (lt_of_le_of_ne (hdegG a) h)
      exact ha (this.trans (by exact_mod_cast (by omega : g - 2 ≤ 2 * g - 3)))
    obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
      have : 0 < (nb G a).card := by rw [← dg, hda]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.1 this
      exact ⟨b, mem_nb.1 hb⟩
    have huv' : G.edist u v ≤ ((g - 2 : ℕ) : ℕ∞) := hcl v hv
    have hva : (((2 * g - 2) - (g - 2) : ℕ) : ℕ∞) ≤ G.edist v a := far_tri ha' huv'
    have hbu : (((2 * g - 2) - 1 : ℕ) : ℕ∞) ≤ G.edist b u := by
      rw [SimpleGraph.edist_comm] at ha'
      exact far_tri ha' (by rw [(edist_eq_one_iff_adj).2 hab]; simp)
    have hvb : (((2 * g - 2 - 1) - (g - 2) : ℕ) : ℕ∞) ≤ G.edist v b := by
      rw [SimpleGraph.edist_comm] at hbu
      exact far_tri hbu huv'
    rw [SimpleGraph.edist_comm] at hbu
    have hua : u ≠ a := far_ne ha' (by omega)
    have hub : u ≠ b := far_ne hbu (by omega)
    have hva' : v ≠ a := far_ne hva (by omega)
    have hvb' : v ≠ b := far_ne hvb (by omega)
    have hnua : ¬ G.Adj u a := far_nadj ha' (by omega)
    have hnvb : ¬ G.Adj v b := far_nadj hvb (by omega)
    set G1 := G.deleteEdges {s(a, b)} with hG1
    have hG1le : G1 ≤ G := deleteEdges_le _
    have an1 : ∀ x y, G.edist x y ≤ G1.edist x y := fun x y => edist_anti hG1le
    have gir1 : Gir G1 g := gir_mono hgirG hG1le
    have gir2 : Gir (G1 ⊔ edge u a) g :=
      gir_add_edge gir1 hua (fun h => hnua (hG1le h)) (far_gir (ha'.trans (an1 u a)) (by omega))
    have gir3 : Gir ((G1 ⊔ edge u a) ⊔ edge v b) g := by
      refine gir_add_edge gir2 hvb' ?_ ?_
      · rw [sup_adj, edge_adj]
        rintro (h | ⟨h | h, -⟩)
        · exact hnvb (hG1le h)
        · exact hab.ne (h.2.symm)
        · exact hva' h.1
      · refine le_trans ?_ (add_le_add_left (edist_sup_edge G1 u a v b) 1)
        rw [min3_add_one]
        refine le_min (far_gir (hvb.trans (an1 v b)) (by omega)) (le_min ?_ ?_)
        · refine (hgirG a b hab).trans ?_
          calc G1.edist a b + 1 ≤ (G1.edist v u + 1) + (G1.edist a b + 1) := le_add_self
            _ = G1.edist v u + 1 + G1.edist a b + 1 := by ring
        · refine (far_gir (hva.trans (an1 v a)) (by omega)).trans ?_
          calc G1.edist v a + 1 ≤ (G1.edist v a + 1) + (G1.edist u b + 1) := le_self_add
            _ = G1.edist v a + 1 + G1.edist u b + 1 := by ring
    refine more ((G1 ⊔ edge u a) ⊔ edge v b)
      ⟨switch_deg G d hdegG u v a b hab hua hub hva' hvb' (by omega) (by omega) huv, gir3⟩ ?_
    have hne2 : s(u, a) ≠ s(v, b) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h', -⟩
      · exact hab.ne h'
      · exact hub h'
    have := card_edges_le (G := G) (G' := (G1 ⊔ edge u a) ⊔ edge v b) {s(a, b)}
      {s(u, a), s(v, b)}
      (by intro e he; simp only [Finset.mem_singleton] at he; subst he; exact hab)
      (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rw [mem_edgeSet, sup_adj, sup_adj, edge_adj]; exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hua⟩)
        · rw [mem_edgeSet, sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hvb'⟩)
      (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hnua
        · exact hnvb)
      (by
        intro e he heR
        rw [edgeSet_sup, edgeSet_sup, hG1, edgeSet_deleteEdges]
        refine Or.inl (Or.inl ⟨he, ?_⟩)
        simpa using heR)
    rw [Finset.card_pair hne2, Finset.card_singleton] at this
    omega
  have h2 : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
    intro v
    have : 1 < (nb G v).card := by rw [← dg, hreg v]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 this
    exact ⟨a, b, hab, mem_nb.1 ha, mem_nb.1 hb⟩
  refine ⟨G, ?_, hreg, hgirG⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨w1, hw1⟩ := hcon
  obtain ⟨a, b, hab, Wa, hWa, hWas⟩ := exists_nonbridge G h2 x0
  obtain ⟨c, e, hce, Wc, hWc, hWcs⟩ := exists_nonbridge G h2 w1
  have rxa : G.Reachable x0 a := hWas a Wa.start_mem_support
  have rxb : G.Reachable x0 b := hWas b Wa.end_mem_support
  have rwc : G.Reachable w1 c := hWcs c Wc.start_mem_support
  have rwe : G.Reachable w1 e := hWcs e Wc.end_mem_support
  have nr : ∀ p q, G.Reachable x0 p → G.Reachable w1 q → ¬ G.Reachable p q := by
    intro p q hp hq hpq
    exact hw1 (hp.trans (hpq.trans hq.symm))
  have nrne : ∀ p q, G.Reachable x0 p → G.Reachable w1 q → p ≠ q := by
    rintro p q hp hq rfl; exact nr p p hp hq (Reachable.refl _)
  have nradj : ∀ p q, G.Reachable x0 p → G.Reachable w1 q → ¬ G.Adj p q := by
    intro p q hp hq hpq; exact nr p q hp hq hpq.reachable
  set G1 := G.deleteEdges {s(a, b)} with hG1
  set H := G1.deleteEdges {s(c, e)} with hH
  have hG1le : G1 ≤ G := deleteEdges_le _
  have hHle : H ≤ G := (deleteEdges_le _).trans hG1le
  have hce1 : G1.Adj c e := by
    rw [hG1, deleteEdges_adj]
    refine ⟨hce, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
    · exact nrne a c rxa rwc h'.symm
    · exact nrne b c rxb rwc h'.symm
  have hWaH : H.Reachable a b := by
    obtain ⟨q1, -, -, hq1e⟩ := transfer_del (S := {s(a, b)}) Wa (by
      intro x hx; simp only [Set.mem_singleton_iff]; rintro rfl; exact hWa hx)
    obtain ⟨q2, -, -, -⟩ := transfer_del (S := {s(c, e)}) q1 (by
      intro x hx; simp only [Set.mem_singleton_iff]; rintro rfl
      rw [hq1e] at hx
      exact nrne c c (hWas c (Walk.fst_mem_support_of_mem_edges _ hx)) rwc rfl)
    exact ⟨q2⟩
  have hWcH : H.Reachable c e := by
    obtain ⟨q1, -, -, hq1e⟩ := transfer_del (S := {s(a, b)}) Wc (by
      intro x hx; simp only [Set.mem_singleton_iff]; rintro rfl
      exact nrne a a rxa (hWcs a (Walk.fst_mem_support_of_mem_edges _ hx)) rfl)
    obtain ⟨q2, -, -, -⟩ := transfer_del (S := {s(c, e)}) q1 (by
      intro x hx; simp only [Set.mem_singleton_iff]; rintro rfl
      rw [hq1e] at hx; exact hWc hx)
    exact ⟨q2⟩
  have hHreach : ∀ p q, G.Reachable p q → H.Reachable p q := by
    refine reach_transfer (fun p q hpq => ?_)
    by_cases h1 : s(p, q) = s(a, b)
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hWaH
      · exact hWaH.symm
    by_cases h3 : s(p, q) = s(c, e)
    · rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hWcH
      · exact hWcH.symm
    refine Adj.reachable ?_
    rw [hH, deleteEdges_adj, hG1, deleteEdges_adj]
    exact ⟨⟨hpq, by simpa using h1⟩, by simpa using h3⟩
  have hHnr : ∀ p q, G.Reachable x0 p → G.Reachable w1 q → H.edist p q = ⊤ := by
    intro p q hp hq
    exact edist_eq_top_of_not_reachable (fun h => nr p q hp hq (h.mono hHle))
  have girH : Gir H g := gir_mono hgirG hHle
  have hac := nrne a c rxa rwc
  have hae := nrne a e rxa rwe
  have hbc := nrne b c rxb rwc
  have hbe := nrne b e rxb rwe
  have gir2 : Gir (H ⊔ edge a c) g :=
    gir_add_edge girH hac (fun h => nradj a c rxa rwc (hHle h)) (by rw [hHnr a c rxa rwc]; simp)
  have gir3 : Gir ((H ⊔ edge a c) ⊔ edge b e) g := by
    refine gir_add_edge gir2 hbe ?_ ?_
    · rw [sup_adj, edge_adj]
      rintro (h | ⟨h | h, -⟩)
      · exact nradj b e rxb rwe (hHle h)
      · exact hab.ne h.1.symm
      · exact hbc h.1
    · refine le_trans ?_ (add_le_add_left (edist_sup_edge H a c b e) 1)
      rw [min3_add_one, hHnr b e rxb rwe, hHnr b c rxb rwc]
      simp only [top_add, min_eq_right le_top]
      have hle2 : H ≤ G.deleteEdges {s(c, e)} := deleteEdges_mono hG1le
      have := (hgirG c e hce).trans (add_le_add_left (edist_anti hle2 (u := c) (v := e)) 1)
      refine le_min (this.trans ?_) le_top
      calc H.edist c e + 1 ≤ (H.edist b a + 1) + (H.edist c e + 1) := le_add_self
        _ = H.edist b a + 1 + H.edist c e + 1 := by ring
  have hG'adm : Adm ((H ⊔ edge a c) ⊔ edge b e) :=
    ⟨merge_deg G d hdegG a b c e hab hce1 hac hae hbc hbe, gir3⟩
  have hle3 : H ≤ (H ⊔ edge a c) ⊔ edge b e := le_sup_left.trans le_sup_left
  have hreachG' : ∀ q, G.Reachable x0 q ∨ q = w1 → ((H ⊔ edge a c) ⊔ edge b e).Reachable x0 q := by
    rintro q (hq | rfl)
    · exact (hHreach _ _ hq).mono hle3
    · have hac' : ((H ⊔ edge a c) ⊔ edge b e).Adj a c := by
        rw [sup_adj, sup_adj, edge_adj]; exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hac⟩)
      exact ((hHreach _ _ rxa).mono hle3).trans (hac'.reachable.trans
        ((hHreach _ _ rwc.symm).mono hle3))
  have hcc : cc G + 1 ≤ cc ((H ⊔ edge a c) ⊔ edge b e) := by
    have hsub : insert w1 (Finset.univ.filter (fun w => G.Reachable x0 w)) ⊆
        Finset.univ.filter (fun w => ((H ⊔ edge a c) ⊔ edge b e).Reachable x0 w) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hreachG' q (hq.symm.imp id id |>.elim Or.inl (fun h => Or.inr h) |> fun h => by
        rcases hq with h | h
        · exact Or.inr h
        · exact Or.inl h)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hw1)] at this
    convert this using 3
  have hE : ec G ≤ ec ((H ⊔ edge a c) ⊔ edge b e) := by
    have hne1 : s(a, b) ≠ s(c, e) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
      · exact hac h'
      · exact hae h'
    have hne2 : s(a, c) ≠ s(b, e) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
      · exact hab.ne h'
      · exact hae h'
    have := card_edges_le (G := G) (G' := (H ⊔ edge a c) ⊔ edge b e) {s(a, b), s(c, e)}
      {s(a, c), s(b, e)}
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hab
        · exact hce)
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [mem_edgeSet, sup_adj, sup_adj, edge_adj]; exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hac⟩)
        · rw [mem_edgeSet, sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hbe⟩)
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact nradj a c rxa rwc
        · exact nradj b e rxb rwe)
      (by
        intro x hx hxR
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxR
        rw [edgeSet_sup, edgeSet_sup, hH, edgeSet_deleteEdges, hG1, edgeSet_deleteEdges]
        exact Or.inl (Or.inl ⟨⟨hx, by simpa using hxR.1⟩, by simpa using hxR.2⟩))
    rw [Finset.card_pair hne1, Finset.card_pair hne2] at this
    omega
  have := hmax _ hG'adm
  simp only [Φ] at this
  have := Nat.mul_le_mul_right (N + 1) hE
  omega

end BaseES

set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase.Corr

open SimpleGraph SignFreeOracle.Separation.ExplicitBase

lemma getD_range_map {N : ℕ} (f : ℕ → Bool) (y : ℕ) :
    ((List.range N).map f).getD y false = (decide (y < N) && f y) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hy : y < N
  · rw [List.getElem?_range hy]; simp [hy]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hy]

lemma any_range_iff {N : ℕ} (f : ℕ → Bool) :
    (List.range N).any f = true ↔ ∃ x < N, f x = true := by
  rw [List.any_eq_true]; simp

/-- BFS correctness: after `k` rounds, the vertices marked are exactly those joined to `u` by a
walk of length at most `k` in any graph `H` whose adjacency matches `adjE`. -/
lemma reach_iff {N : ℕ} (t : List Bool) (a b : ℕ) (H : SimpleGraph (Fin N))
    (hA : ∀ x y : Fin N, adjE N t a b x y = true ↔ H.Adj x y) (u : Fin N) :
    ∀ (k : ℕ) (y : Fin N), (reachSet N t a b u k).getD y false = true ↔
      ∃ p : H.Walk y u, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro y
    simp only [reachSet, Function.iterate_zero, id_eq, getD_range_map, y.isLt, decide_true,
      Bool.true_and, beq_iff_eq, Nat.le_zero]
    constructor
    · intro h
      have : y = u := Fin.ext h
      subst this
      exact ⟨Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      have := Walk.eq_of_length_eq_zero hp
      rw [this]
  | succ k ih =>
    intro y
    have hstep : (reachSet N t a b u (k + 1)) = reachStep N t a b (reachSet N t a b u k) := by
      simp only [reachSet]; rw [Function.iterate_succ_apply']
    rw [hstep, reachStep, getD_range_map]
    simp only [y.isLt, decide_true, Bool.true_and, Bool.or_eq_true, any_range_iff,
      Bool.and_eq_true]
    constructor
    · rintro (h | ⟨x, hx, hR, hadj⟩)
      · obtain ⟨p, hp⟩ := (ih y).1 h
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (ih ⟨x, hx⟩).1 hR
        have hH : H.Adj ⟨x, hx⟩ y := (hA ⟨x, hx⟩ y).1 hadj
        exact ⟨Walk.cons hH.symm p, by simp; omega⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl ((ih _).2 ⟨Walk.nil, by simp⟩)
      | @cons _ x _ h q =>
        right
        refine ⟨x.val, x.isLt, (ih x).2 ⟨q, by simp at hp; omega⟩, ?_⟩
        exact (hA x y).2 h.symm

/-- The graph read from a table. -/
def tg (N : ℕ) (t : List Bool) : SimpleGraph (Fin N) where
  Adj u v := adjB N t u v = true
  symm := ⟨by
    intro u v h
    simp only [adjB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h ⊢
    exact ⟨fun e => h.1 e.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro v h
    simp [adjB] at h⟩

lemma tg_adj {N : ℕ} {t : List Bool} {u v : Fin N} : (tg N t).Adj u v ↔ adjB N t u v = true :=
  Iff.rfl

lemma adjE_full {N : ℕ} (t : List Bool) (x y : Fin N) :
    adjE N t N N x y = true ↔ (tg N t).Adj x y := by
  have hx := x.isLt
  have hy := y.isLt
  rw [tg_adj, adjE]
  have h1 : (x.val == N) = false := by simp; omega
  simp [h1]

lemma adjE_del {N : ℕ} (t : List Bool) (u w x y : Fin N) :
    adjE N t u w x y = true ↔ ((tg N t).deleteEdges {s(u, w)}).Adj x y := by
  rw [deleteEdges_adj, tg_adj, adjE, Set.mem_singleton_iff, Sym2.eq_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, Fin.val_inj]
  tauto


lemma all_range_iff {N : ℕ} (f : ℕ → Bool) :
    (List.range N).all f = true ↔ ∀ x < N, f x = true := by
  rw [List.all_eq_true]; simp

lemma degB_eq {N : ℕ} (t : List Bool) (v : Fin N) : degB N t v = BaseES.dg (tg N t) v := by
  classical
  rw [degB, BaseES.dg, BaseES.nb, ← List.map_coe_finRange_eq_range, List.filter_map,
    List.length_map, ← List.toFinset_finRange, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange N).filter _), List.toFinset_filter]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [tg_adj]

lemma regular_iff {n N : ℕ} (t : List Bool) :
    regularB n N t = true ↔ ∀ v : Fin N, BaseES.dg (tg N t) v = n := by
  rw [regularB, all_range_iff]
  constructor
  · intro h v
    have := h v v.isLt
    rw [beq_iff_eq, degB_eq] at this
    exact this
  · intro h x hx
    rw [beq_iff_eq]
    have := h ⟨x, hx⟩
    rw [← degB_eq] at this
    exact this

lemma connected_iff {N : ℕ} (hN : 0 < N) (t : List Bool) :
    connectedB N t = true ↔ ∀ v : Fin N, (tg N t).Reachable ⟨0, hN⟩ v := by
  have key := reach_iff t N N (tg N t) (adjE_full t) ⟨0, hN⟩ N
  rw [connectedB, all_range_iff]
  constructor
  · intro h v
    obtain ⟨p, -⟩ := (key v).1 (h v v.isLt)
    exact ⟨p.reverse⟩
  · intro h x hx
    refine (key ⟨x, hx⟩).2 ?_
    classical
    obtain ⟨p⟩ := (h ⟨x, hx⟩).symm
    refine ⟨p.bypass, ?_⟩
    have := (Walk.bypass_isPath p).length_lt
    rw [Fintype.card_fin] at this
    omega

lemma girth_iff {N g : ℕ} (hg : 2 ≤ g) (t : List Bool) :
    girthB N g t = true ↔ BaseES.Gir (tg N t) g := by
  rw [girthB, all_range_iff]
  simp only [all_range_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h U W hUW
    have hfalse : (reachSet N t U W U (g - 2)).getD W false = false := by
      rcases h U U.isLt W W.isLt with h1 | h1
      · rw [tg_adj] at hUW; rw [hUW] at h1; exact absurd h1 (by simp)
      · exact h1
    have key := reach_iff t U W _ (adjE_del t U W) U (g - 2) W
    by_contra hlt
    rw [not_le] at hlt
    have hne : ((tg N t).deleteEdges {s(U, W)}).edist U W ≠ ⊤ := by
      intro he; rw [he] at hlt; simp at hlt
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    rw [← hp] at hlt
    have hl : p.length + 1 < g := by exact_mod_cast hlt
    have : (reachSet N t U W U (g - 2)).getD W false = true :=
      key.2 ⟨p.reverse, by rw [Walk.length_reverse]; omega⟩
    rw [hfalse] at this; exact absurd this (by simp)
  · intro h x hx w hw
    by_cases hadj : adjB N t x w = true
    · right
      have hG := h ⟨x, hx⟩ ⟨w, hw⟩ hadj
      have key := reach_iff t x w _ (adjE_del t ⟨x, hx⟩ ⟨w, hw⟩) ⟨x, hx⟩ (g - 2) ⟨w, hw⟩
      cases hc : (reachSet N t x w x (g - 2)).getD w false
      · rfl
      · obtain ⟨p, hp⟩ := key.1 hc
        have h1 := edist_le p.reverse
        rw [Walk.length_reverse] at h1
        have h2 : (g : ℕ∞) ≤ ((g - 2 + 1 : ℕ) : ℕ∞) := by
          refine hG.trans ?_
          push_cast
          gcongr
          exact h1.trans (by exact_mod_cast hp)
        have : g ≤ g - 2 + 1 := by exact_mod_cast h2
        omega
    · left
      simpa using hadj

end SignFreeOracle.Separation.ExplicitBase.Corr


set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase.Corr2

open SimpleGraph SignFreeOracle.Separation.ExplicitBase

/-- Little-endian value of a bit list. -/
def valOf : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (valOf l)

lemma valOf_lt (l : List Bool) : valOf l < 2 ^ l.length := by
  induction l with
  | nil => simp [valOf]
  | cons b l ih =>
    simp only [valOf, List.length_cons, Nat.bit_val, pow_succ]
    cases b <;> simp <;> omega

lemma tableOf_valOf (l : List Bool) : tableOf l.length (valOf l) = l := by
  induction l with
  | nil => simp [tableOf]
  | cons b l ih =>
    rw [tableOf, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [valOf, Nat.testBit_bit_zero]
    congr 1
    conv_rhs => rw [← ih, tableOf]
    apply List.map_congr_left
    intro i _
    simp [Nat.testBit_bit_succ]

/-- Search invariant. -/
lemma search_inv (n N g : ℕ) (i : ℕ) :
    let s := (searchStep n N g)^[i] (0, false)
    (s.2 = true ∧ checkB n N g (tableOf (N * N) s.1) = true) ∨
      (s = (i, false) ∧ ∀ c < i, checkB n N g (tableOf (N * N) c) = false) := by
  induction i with
  | zero => right; simp
  | succ i ih =>
    simp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [searchStep, if_pos h1]
      exact ⟨h1, h2⟩
    · rw [h1, searchStep]
      simp only [Bool.false_eq_true, if_false]
      by_cases hc : checkB n N g (tableOf (N * N) i) = true
      · left; rw [if_pos hc]; exact ⟨rfl, hc⟩
      · right
        rw [if_neg hc]
        refine ⟨rfl, fun c hc' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
        · exact h2 c h
        · subst h; simpa using hc

lemma search_found (n N g : ℕ) (c : ℕ) (hc : c < 2 ^ (N * N))
    (hcheck : checkB n N g (tableOf (N * N) c) = true) :
    checkB n N g (tableOf (N * N) ((searchStep n N g)^[2 ^ (N * N)] (0, false)).1) = true := by
  rcases search_inv n N g (2 ^ (N * N)) with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h c hc] at hcheck; exact absurd hcheck (by simp)

/-- The table of a graph on `Fin N`. -/
def tableOfGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : List Bool :=
  (List.range (N * N)).map (fun i =>
    if h : i < N * N then decide (G.Adj ⟨i / N, Nat.div_lt_of_lt_mul h⟩
      ⟨i % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩) else false)

lemma tableOfGraph_getD {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (u v : Fin N) :
    (tableOfGraph G).getD (u * N + v) false = decide (G.Adj u v) := by
  have hu := u.isLt
  have hv := v.isLt
  have hlt : u.val * N + v.val < N * N := by nlinarith
  rw [tableOfGraph, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some, dif_pos hlt]
  have h1 : (u.val * N + v.val) / N = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]
  have h2 : (u.val * N + v.val) % N = v.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  congr 2 <;> apply Fin.ext <;> simp [h1, h2]

lemma tableOfGraph_length {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (tableOfGraph G).length = N * N := by
  simp [tableOfGraph]

lemma adjB_tableOfGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (u v : Fin N) :
    adjB N (tableOfGraph G) u v = true ↔ G.Adj u v := by
  rw [adjB, tableOfGraph_getD, tableOfGraph_getD]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.loopless.irrefl u (by rw [Fin.val_inj] at e; rw [e] at h ⊢; exact h),
      Or.inl h⟩

end SignFreeOracle.Separation.ExplicitBase.Corr2


set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase.Corr3

open SimpleGraph SignFreeOracle.Separation SignFreeOracle.Separation.ExplicitBase

lemma logs (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ logN n ∧ logN n < (L0 n : ℝ) := by
  constructor
  · show ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  · show Real.logb 2 n < (L0 n : ℝ)
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    exact_mod_cast this

lemma baseN_real (n : ℕ) : ((baseN n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) ^ 3 * (L0 n : ℝ) ^ 2) := by
  rw [baseN, expo]; push_cast; rw [← Real.rpow_natCast]; push_cast; rfl

lemma sqrt_big (n : ℕ) (hn : 1000000 ≤ n) : 200 * (Nat.sqrt n + 1) < n := by
  have h1 : 1000 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have h2 := Nat.sqrt_le' n
  nlinarith

lemma param_big (n : ℕ) (hn : 1000000 ≤ n) :
    (n + 1) ^ (2 * girthBound n) < baseN n := by
  have hlt := sqrt_big n hn
  have hL : 1 ≤ L0 n := by simp [L0]
  have hexp : L0 n * (2 * girthBound n) < expo n := by
    rw [girthBound, expo]
    have hL2 : 0 < L0 n * L0 n := by positivity
    have : L0 n * (2 * (100 * n ^ 2 * (Nat.sqrt n + 1) * L0 n)) =
        (200 * (Nat.sqrt n + 1)) * (n ^ 2 * (L0 n * L0 n)) := by ring
    rw [this]
    have : n ^ 3 * L0 n ^ 2 = n * (n ^ 2 * (L0 n * L0 n)) := by ring
    rw [this]
    apply Nat.mul_lt_mul_of_pos_right hlt
    positivity
  calc (n + 1) ^ (2 * girthBound n) ≤ (2 ^ L0 n) ^ (2 * girthBound n) :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n) _
    _ = 2 ^ (L0 n * (2 * girthBound n)) := by rw [← pow_mul]
    _ < 2 ^ expo n := Nat.pow_lt_pow_right (by norm_num) hexp


open Corr Corr2 in
theorem main : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → BaseConditions n (baseN n) (baseGraph n) := by
  classical
  refine ⟨1000000, fun n hn => ?_⟩
  set N := baseN n with hNdef
  set g := girthBound n with hgdef
  have hexp1 : 1 ≤ expo n := by
    rw [expo]; have : 1 ≤ L0 n := by simp [L0]
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hN : 0 < N := by rw [hNdef, baseN]; positivity
  have hEven : Even (Fintype.card (Fin N)) := by
    rw [Fintype.card_fin, hNdef, baseN]
    exact (Nat.even_pow' (by omega)).2 even_two
  have hg3 : 3 ≤ g := by
    rw [hgdef, girthBound]
    have h1 : 1 ≤ L0 n := by simp [L0]
    have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 100 * n ^ 2 * (n.sqrt + 1) := by
      have : 1 ≤ n.sqrt + 1 := by omega
      calc 1 ≤ 100 * 1 * 1 := by norm_num
        _ ≤ 100 * n ^ 2 * (n.sqrt + 1) := by gcongr
    calc 3 ≤ 3 * 1 := by norm_num
      _ ≤ 100 * n ^ 2 * (n.sqrt + 1) * L0 n := by
        have : 3 ≤ 100 * n ^ 2 * (n.sqrt + 1) := by nlinarith
        exact Nat.mul_le_mul this h1
  obtain ⟨G, hreach, hdeg, hgir⟩ := BaseES.erdos_sachs (V := Fin N) n g (by omega) hg3 hEven
    (by rw [Fintype.card_fin]; exact param_big n hn) ⟨0, hN⟩
  have htg : tg N (tableOfGraph G) = G := by
    ext u v; rw [tg_adj]; exact adjB_tableOfGraph G u v
  have hcheck : checkB n N g (tableOfGraph G) = true := by
    simp only [checkB, Bool.and_eq_true]
    refine ⟨⟨(regular_iff _).2 ?_, (connected_iff hN _).2 ?_⟩, (girth_iff (by omega) _).2 ?_⟩
    · rw [htg]; exact hdeg
    · rw [htg]; exact hreach
    · rw [htg]; exact hgir
  have hc : valOf (tableOfGraph G) < 2 ^ (N * N) := by
    have := valOf_lt (tableOfGraph G); rwa [tableOfGraph_length] at this
  have hc2 : tableOf (N * N) (valOf (tableOfGraph G)) = tableOfGraph G := by
    have := tableOf_valOf (tableOfGraph G); rwa [tableOfGraph_length] at this
  have hfound : checkB n N g (baseTable n) = true := by
    have := search_found n N g _ hc (by rw [hc2]; exact hcheck)
    exact this
  simp only [checkB, Bool.and_eq_true] at hfound
  obtain ⟨⟨hreg, hcon⟩, hgirth⟩ := hfound
  have hB : baseGraph n = tg N (baseTable n) := rfl
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlog1, hlog2⟩ := logs n hn1
  have hlog0 : (0 : ℝ) ≤ logN n := le_trans (by positivity) hlog1
  have hlog3 : (3 : ℝ) ≤ logN n := by
    have : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hlog1
  have hL0le : (L0 n : ℝ) ≤ logN n + 1 := by
    simp only [L0]; push_cast; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    exact (connected_iff_exists_forall_reachable _).2 ⟨_, (connected_iff hN _).1 hcon⟩
  · intro v
    rw [hB, ← BaseES.dg_eq_natCard]
    exact (regular_iff _).1 hreg v
  · rw [baseN_real]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : logN n ^ 2 ≤ (L0 n : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 hlog2.le 2
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  · rw [baseN_real]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (L0 n : ℝ) ^ 2 ≤ (logN n + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL0le 2
    have h2 : (logN n + 1) ^ 2 ≤ 2 * logN n ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  · intro v p hp
    have hG : BaseES.Gir (tg N (baseTable n)) g := (girth_iff (by omega) _).1 hgirth
    have h1 := BaseES.gir_cycle hG v p hp
    have hs : Real.sqrt n ≤ (Nat.sqrt n : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ.le
    have h2 : 100 * (n : ℝ) ^ 2 * Real.sqrt n * logN n ≤ g := by
      rw [hgdef, girthBound]; push_cast
      have hA : 0 ≤ 100 * (n : ℝ) ^ 2 := by positivity
      have := mul_le_mul (mul_le_mul_of_nonneg_left hs hA) hlog2.le hlog0 (by positivity)
      linarith
    exact h2.trans (by exact_mod_cast h1)

end SignFreeOracle.Separation.ExplicitBase.Corr3


open SignFreeOracle.Separation SignFreeOracle.Separation.ExplicitBase in
theorem solution :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → BaseConditions n (baseN n) (baseGraph n) :=
  SignFreeOracle.Separation.ExplicitBase.Corr3.main
