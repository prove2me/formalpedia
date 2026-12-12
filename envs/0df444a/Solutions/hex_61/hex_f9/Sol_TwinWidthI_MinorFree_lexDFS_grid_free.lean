-- Prove2me | solution 1 for TwinWidthI.MinorFree.lexDFS_grid_free
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:55:07.319043+00:00
-- url     : https://prove2.me/submissions/4c9f0ed1-60cf-4550-8cfb-69bd344803ae

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_31.hex_c4.Def_TwinWidthI_MinorFree_Setting
import Definitions.hex_6e.hex_94.Def_TwinWidthI_MinorFree_LexDFS

/- DFS cones are intervals in discovery order. A child cone is a remaining component. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
abbrev r (σ : V ≃ Fin n) (x : V) := (σ x).val

theorem req (h : r σ x = r σ y) : x = y := σ.injective (Fin.ext h)

/-- A descendant is discovered before the first return below the root. -/
def anc (σ : V ≃ Fin n) (p : V → V) (a b : V) : Prop :=
  r σ a ≤ r σ b ∧ ∀ z, r σ a < r σ z → r σ z ≤ r σ b → r σ a ≤ r σ (p z)

theorem refl (a : V) : anc σ p a a :=
  ⟨le_rfl, fun _ h l => (h.not_ge l).elim⟩

theorem anc.seg (h : anc σ p a b) (l : r σ a ≤ r σ x) (u : r σ x ≤ r σ b) :
    anc σ p a x := ⟨l, fun _ i j => h.2 _ i (j.trans u)⟩

theorem anc.tr (h : anc σ p a b) (h' : anc σ p b c) : anc σ p a c := by
  refine ⟨h.1.trans h'.1, fun z i j => ?_⟩
  rcases le_or_gt (r σ z) (r σ b) with l|l
  · exact h.2 z i l
  · exact h.1.trans (h'.2 z l j)

theorem anc.above (h : anc σ p a b) (l : r σ x ≤ r σ a) (h' : anc σ p x b) :
    anc σ p x a := h'.seg l h.1

theorem edge (d : IsDFSOrder G σ p) (e : G.Adj a b) (l : r σ a ≤ r σ b) : anc σ p a b :=
  ⟨l, fun z i j => ((d z).2 (Nat.zero_le _ |>.trans_lt i)).1.2.2 a i ⟨b, j, e⟩⟩

theorem pare (d : IsDFSOrder G σ p) (h : 0 < r σ b) :
    r σ (p b) < r σ b ∧ G.Adj (p b) b :=
  ⟨((d b).2 h).1.1, ((d b).2 h).2⟩

theorem child (d : IsDFSOrder G σ p) (h : anc σ p w b) (l : r σ w < r σ b) :
    ∃ c, p c = w ∧ r σ w < r σ c ∧ anc σ p c b := by
  obtain ⟨c, hc, hm⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c => r σ w < r σ c ∧ anc σ p c b) (r σ)
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, refl _⟩⟩
  obtain ⟨l', h'⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨i,e⟩ := pare d (Nat.zero_le _ |>.trans_lt l')
  refine ⟨c, req (le_antisymm (le_of_not_gt ?_) (h.2 _ l' h'.1)),l',h'⟩
  intro hh
  exact i.not_ge (hm (p c) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hh, (edge d e i.le).tr h'⟩))

def cone (σ : V ≃ Fin n) (p : V → V) (x : V) : Set V := {y | anc σ p x y}

theorem separate (ca : p a = w) (wa : r σ w < r σ a)
    (cb : p b = w) (wb : r σ w < r σ b) (ne : a ≠ b) :
    Disjoint (cone σ p a) (cone σ p b) := by
  rw [Set.disjoint_left]
  intro x (i : anc σ p a x) (j : anc σ p b x)
  rcases lt_trichotomy (r σ a) (r σ b) with l|l|l
  · exact wa.not_ge (cb ▸ i.2 b l j.1)
  · exact ne (req l)
  · exact wb.not_ge (ca ▸ j.2 a l i.1)

theorem coneReach {b : V} (d : IsDFSOrder G σ p) {k : ℕ} (l : k ≤ r σ a) (h : anc σ p a b) :
    (undiscGraph G σ k).Reachable a b := by
  rcases h.1.eq_or_lt with e|i
  · rw [req e]
  obtain ⟨j,t⟩ := pare d (Nat.zero_le _ |>.trans_lt i)
  have l' := h.2 b i le_rfl
  exact (coneReach (b := p b) d l (h.seg l' j.le)).trans
    (Adj.reachable (G := undiscGraph G σ k) ⟨t, l.trans l', l.trans i.le⟩)
termination_by r σ b

theorem reachCone (d : IsDFSOrder G σ p) {k : ℕ} (l : k ≤ r σ a) (u : r σ (p a) < k)
    (h : (undiscGraph G σ k).Reachable a b) : anc σ p a b := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact refl _
  | @tail y z _ h ih =>
    rcases le_total (r σ y) (r σ z) with i|i
    · exact ih.tr (edge d h.1 i)
    have hz := edge d h.1.symm i
    refine ih.seg (le_of_not_gt fun hz' => ?_) i
    exact u.not_ge (h.2.2.trans (hz.2 _ hz' ih.1))

end TwinWidthI.MinorFree.LexProof

/- Connectivity via predicates constant on every edge, and the branch-set minor criterion. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {S T : Set V} {P : V → Prop}

def constEdge (G : SimpleGraph V) (S : Set V) (P : V → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y)
def link (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ P, constEdge G S P → ∀ x ∈ S, ∀ y ∈ S, P x ↔ P y
def touch (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, G.Adj x y
def sees (G : SimpleGraph V) (z : V) (S : Set V) : Prop :=
  ∃ y ∈ S, G.Adj z y

theorem constEdge.sub (h : constEdge G S P) (l : T ⊆ S) : constEdge G T P :=
  fun x i y j => h x (l i) y (l j)

theorem link.connected (h : link G S) (hn : S.Nonempty) : (G.induce S).Connected := by
  letI : Nonempty S := hn.to_subtype
  constructor
  intro x y
  let P := fun z => ∃ hz : z ∈ S, (G.induce S).Reachable x ⟨z,hz⟩
  have hc : constEdge G S P := by
    intro a i b j e
    have f : (G.induce S).Adj ⟨a,i⟩ ⟨b,j⟩ := e
    exact ⟨fun ⟨_,p⟩ => ⟨j,p.trans f.reachable⟩,fun ⟨_,p⟩ => ⟨i,p.trans f.symm.reachable⟩⟩
  exact ((h P hc x x.2 y y.2).mp ⟨x.2,Reachable.rfl⟩).choose_spec

theorem link.union (s : link G S) (t : link G T) (e : touch G S T) : link G (S ∪ T) := by
  obtain ⟨a,i,b,j,f⟩ := e
  intro P h x l y m
  have hh : ∀ z ∈ S ∪ T, P z ↔ P a := by
    rintro z (k|k)
    · exact s P (h.sub Set.subset_union_left) z k a i
    · exact (t P (h.sub Set.subset_union_right) z k b j).trans (h b (.inr j) a (.inl i) f.symm)
  exact (hh x l).trans (hh y m).symm

theorem lone (a : V) : link G {a} := by
  intro P h x i y j
  rw [Set.mem_singleton_iff.mp i, Set.mem_singleton_iff.mp j]

theorem link_par (d : IsDFSOrder G σ p) {a : V}
    (h : ∀ x ∈ S, anc σ p a x)
    (pc : ∀ x ∈ S, r σ a < r σ x → p x ∈ S) : link G S := by
  intro P e x l y m
  have hi : ∀ z ∈ S, P z ↔ P a := by
    intro z i
    induction z using WellFounded.induction (measure (r σ)).wf with
    | h z ih =>
      rcases (h z i).1.eq_or_lt with eq|lt
      · rw [req eq]
      have j := pc z i lt
      obtain ⟨k,f⟩ := pare d (Nat.zero_le _ |>.trans_lt lt)
      exact (e z i _ j f.symm).trans (ih _ k j)
  exact (hi _ l).trans (hi _ m).symm

theorem link_cone (d : IsDFSOrder G σ p) (a : V) : link G (cone σ p a) := by
  refine link_par d (a := a) (fun _ h => h) ?_
  intro x (h : anc σ p a x) i
  exact h.seg (h.2 x i le_rfl) (pare d (Nat.zero_le _ |>.trans_lt i)).1.le

theorem biclique {t : ℕ} (A B : Fin t → Set V)
    (a : ∀ i, link G (A i)) (b : ∀ i, link G (B i))
    (aa : Pairwise fun i j => Disjoint (A i) (A j))
    (bb : Pairwise fun i j => Disjoint (B i) (B j))
    (ab : ∀ i j, Disjoint (A i) (B j))
    (e : ∀ i j, touch G (A i) (B j)) :
    IsMinor (⊤ : SimpleGraph (Fin t)) G := by
  refine ⟨fun i => A i ∪ B i,fun i => ?_,fun i j l => ?_,fun i j _ => ?_⟩
  · obtain ⟨x,hx,_⟩ := e i i
    have hn : (A i ∪ B i).Nonempty := ⟨x,.inl hx⟩
    exact ⟨hn, ((a i).union (b i) (e i i)).connected hn⟩
  · exact disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨aa l,ab _ _⟩,
      disjoint_sup_right.mpr ⟨(ab _ _).symm, bb l⟩⟩
  · obtain ⟨x,hx,y,hy,f⟩ := e i j
    exact ⟨x,.inl hx,y,.inr hy,f⟩

end TwinWidthI.MinorFree.LexProof

/- Minimal rooted spans and a greedy packing argument for disjoint spans. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {I : Type} {f : I → V}
def topOf (σ : V ≃ Fin n) (p : V → V) (f : I → V) (v : V) : Prop :=
  (∀ i, anc σ p v (f i)) ∧ ∀ u, (∀ i, anc σ p u (f i)) → r σ u ≤ r σ v

def span (σ : V ≃ Fin n) (p : V → V) (f : I → V) (v : V) : Set V :=
  {z | anc σ p v z ∧ ∃ i, anc σ p z (f i)}

theorem mkTop (h : ∀ i, anc σ p a (f i)) : ∃ v, topOf σ p f v := by
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image
    (Finset.univ.filter fun u => ∀ i, anc σ p u (f i)) (r σ)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact ⟨v, (Finset.mem_filter.mp hv).2,fun u hu =>
    hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)⟩

theorem topOf.mem (h : topOf σ p f w) (i : I) : f i ∈ span σ p f w :=
  ⟨h.1 i,i,refl _⟩

theorem link_span (d : IsDFSOrder G σ p) (f : I → V) (w : V) :
    link G (span σ p f w) := by
  refine link_par d (a := w) (fun _ h => h.1) ?_
  rintro x ⟨(h : anc σ p w x),i,l⟩ lt
  obtain ⟨k,e⟩ := pare d (Nat.zero_le _ |>.trans_lt lt)
  exact ⟨h.seg (h.2 x lt le_rfl) k.le, i, (edge d e k.le).tr l⟩

theorem pack [Nonempty I] {J : Type} [DecidableEq J] (σ : V ≃ Fin n) (p : V → V)
    (f : J → I → V) (v : J → V)
    (htop : ∀ j, topOf σ p (f j) (v j)) (m u : ℕ) (hm : 0 < m) (s : Finset J) (hs : u * m ≤ s.card)
    (bound : ∀ w, (s.filter fun j => w ∈ span σ p (f j) (v j)).card ≤ m) :
    ∃ A : Finset J, A ⊆ s ∧ A.card = u ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (span σ p (f i) (v i)) (span σ p (f j) (v j)) := by
  induction u generalizing s with
  | zero => exact ⟨∅,by simp⟩
  | succ u ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image (fun j => r σ (v j)) (Finset.card_pos.mp (by omega))
    let T := s.filter fun j => v a ∈ span σ p (f j) (v j)
    have hc : T.card ≤ m := bound _
    have hs' : u * m ≤ (s \ T).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      change u * m ≤ s.card - T.card
      omega
    obtain ⟨A,hA,ca,pa⟩ := ih (s \ T) hs' (fun w =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (bound w))
    have ds : ∀ j ∈ A, Disjoint (span σ p (f a) (v a)) (span σ p (f j) (v j)) := by
      intro j k
      obtain ⟨l,nj⟩ := Finset.mem_sdiff.mp (hA k)
      rw [Set.disjoint_left]
      rintro x ⟨ia,_⟩ ⟨ij,i,ii⟩
      exact nj (Finset.mem_filter.mpr ⟨l,ij.seg (hmax j l) ia.1,i,ia.tr ii⟩)
    by_cases h : a ∈ A
    ·
      have ha' := Finset.mem_sdiff.mp (hA h)
      exact False.elim (ha'.2 (Finset.mem_filter.mpr ⟨ha,by
        exact ⟨refl _, _, (htop a).1 (Classical.arbitrary I)⟩⟩))
    refine ⟨insert a A,Finset.insert_subset ha (hA.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem h, ca], ?_⟩
    intro i li j lj ne
    rcases Finset.mem_insert.mp li with rfl|hi <;> rcases Finset.mem_insert.mp lj with rfl|hj
    · exact (ne rfl).elim
    · exact ds j hj
    · exact (ds _ hi).symm
    · exact pa _ hi _ hj ne

end TwinWidthI.MinorFree.LexProof

/- Lexicographic domination of the words of later sibling cones. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
theorem first_lt {m : ℕ} {f g : Fin m → Bool} (i : Fin m) (h : ∀ j < i, f j = g j)
    (lt : f i < g i) : List.ofFn f < List.ofFn g := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    induction i using Fin.cases with
    | zero => exact List.Lex.rel lt
    | succ i =>
      rw [h 0 (Fin.succ_pos i)]
      exact List.Lex.cons (ih (f := fun j => f j.succ) (g := fun j => g j.succ)
        i (fun j l => h _ (Fin.succ_lt_succ_iff.mpr l)) lt)

noncomputable def word {V : Type} (G : SimpleGraph V) (σ : V ≃ Fin n) (a b : V) (i : Fin (r σ a)) : Bool :=
  decide (∃ y, r σ a ≤ r σ y ∧ (undiscGraph G σ (r σ a)).Reachable b y ∧
    G.Adj y (σ.symm ⟨i,i.isLt.trans (σ a).isLt⟩))

theorem word_iff (d : IsDFSOrder G σ p) (l : r σ a ≤ r σ b) (u : r σ (p b) < r σ a)
    (i : Fin (r σ a)) :
    word G σ a b i = true ↔
    sees G (σ.symm ⟨i,i.isLt.trans (σ a).isLt⟩) (cone σ p b) := by
  unfold word
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨y,_,h,e⟩ => ⟨y,reachCone d l u h,e.symm⟩,
    fun ⟨y,h,e⟩ => ⟨y,l.trans (show anc σ p b y from h).1,coneReach d l h,e.symm⟩⟩

def lexDom (G : SimpleGraph V) (σ : V ≃ Fin n) (L : ℕ) (A B : Set V) : Prop :=
  ∀ z, r σ z < L → (∀ y, r σ y < r σ z → (sees G y A ↔ sees G y B)) → sees G z B → sees G z A

theorem coneLex (d : IsLexDFSOrder G σ p) (ca : p a = w) (wa : r σ w < r σ a)
    (cb : p b = w) (ab : r σ a ≤ r σ b) :
    lexDom G σ (r σ w) (cone σ p a) (cone σ p b) := by
  intro z l h hb
  by_contra ha
  have ap := Nat.zero_le _ |>.trans_lt wa
  have e := (pare (b := b) d.1 (ap.trans_le ab)).2
  rw [cb,←ca] at e
  have co : List.ofFn (word G σ a b) ≤ List.ofFn (word G σ a a) := by
    exact d.2 _ ap b ab e
  have a0 := word_iff (a := a) (b := a) d.1 le_rfl (by rw [ca]; exact wa)
  have b0 := word_iff d.1 ab (by rw [cb]; exact wa)
  apply co.not_gt
  apply first_lt (⟨r σ z,l.trans wa⟩ : Fin (r σ a))
  · intro j hj
    apply Bool.eq_iff_iff.mpr
    rw [a0,b0]
    apply h
    simpa [r] using (show r σ (σ.symm ⟨j,j.isLt.trans (σ a).isLt⟩) < r σ z from
      by simpa [r] using (show j.val < r σ z from hj))
  · have sa := a0 ⟨r σ z,l.trans wa⟩
    have sb := b0 ⟨r σ z,l.trans wa⟩
    simp only [r, Fin.eta, Equiv.symm_apply_apply] at sa sb
    exact Bool.lt_iff.mpr ⟨Bool.eq_false_iff.mpr (ha ∘ sa.mp), sb.mpr hb⟩

end TwinWidthI.MinorFree.LexProof

/- The first new neighbor after a common prefix is monotone across groups. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}

structure Family (G : SimpleGraph V) (σ : V ≃ Fin n) (p : V → V) (w : V)
    (t L : ℕ) (C : Fin m → Fin q → Set V) : Prop where
  dfs : IsDFSOrder G σ p
  nom : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G
  qt : 0 < q
  cut : L ≤ r σ w
  dom : ∀ j h, j < h → ∀ i i', lexDom G σ (r σ w) (C j i) (C h i')
  sep : ∀ j h, j ≠ h → ∀ i i', Disjoint (C j i) (C h i')
  conn : ∀ j i, link G (C j i)
  under : ∀ j i, ∀ x ∈ C j i, anc σ p w x ∧ r σ w < r σ x
  tags : ∀ j, ∃ f : Fin t → V, Function.Injective f ∧ ∀ l, r σ (f l) < L ∧ ∃ i, sees G (f l) (C j i)

def Common (G : SimpleGraph V) (σ : V ≃ Fin n) (C : Fin m → Fin q → Set V)
    (S : Finset (Fin m)) (k : ℕ) (K : Finset V) : Prop :=
  (∀ x ∈ K, r σ x < k) ∧ ∀ j ∈ S, ∀ i x, r σ x < k → (sees G x (C j i) ↔ x ∈ K)

theorem small (d : Family G σ p w t L C) (kl : k ≤ L)
    (hs : t ≤ S.card) (h : Common G σ C S k K) : K.card < t := by
  by_contra! hc
  let i : Fin q := ⟨0,d.qt⟩
  let J := S.orderEmbOfCardLe hs
  have hj : ∀ a, J a ∈ S := fun a => Finset.orderEmbOfCardLe_mem _ _ _
  obtain ⟨f⟩ : Nonempty (Fin t ↪ ↥K) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hc
  refine d.nom (biclique (fun a => {(f a).val}) (fun a => C (J a) i)
    (fun _ => lone _) (fun _ => d.conn _ _) ?_ ?_ ?_ ?_)
  · intro a b ne
    exact Set.disjoint_singleton.mpr (fun e => ne (f.injective (Subtype.ext e)))
  · intro a b ne
    exact d.sep _ _ (J.injective.ne ne) _ _
  · intro a b
    rw [Set.disjoint_singleton_left]
    intro l
    exact (d.under _ _ _ l).2.not_ge (le_trans (h.1 _ (f a).2).le (kl.trans d.cut))
  · intro a b
    exact ⟨_,rfl,(h.2 _ (hj b) _ _ (h.1 _ (f a).2)).mpr (f a).2⟩

def First (G : SimpleGraph V) (σ : V ≃ Fin n) (k L : ℕ) (T : Set V) (x : V) : Prop :=
  k ≤ r σ x ∧ r σ x < L ∧ sees G x T ∧
    ∀ y, k ≤ r σ y → r σ y < r σ x → ¬ sees G y T

theorem next_tag (d : Family G σ p w t L C)
    (h : Common G σ C S k K) (hc : K.card < t) {j : Fin m} (hj : j ∈ S) :
    ∃ i x, k ≤ r σ x ∧ r σ x < L ∧ sees G x (C j i) := by
  obtain ⟨f,hf,tf⟩ := d.tags j
  by_contra hn
  have z : ∀ l, f l ∈ K := by
    intro l
    obtain ⟨lt,i,e⟩ := tf l
    exact (h.2 _ hj _ _ (lt_of_not_ge fun hh => hn ⟨i,f l,hh,lt,e⟩)).mp e
  have := Fintype.card_le_of_injective (fun l => (⟨f l,z l⟩ : ↥K))
    (fun _ _ e => hf (congrArg Subtype.val e))
  simp only [Fintype.card_fin,Fintype.card_coe] at this
  omega

theorem first_of_later (d : Family G σ p w t L C)
    (h : Common G σ C S k K) (hc : K.card < t)
    {j j' : Fin m} (hj : j ∈ S) (hj' : j' ∈ S) (l : j < j') (i : Fin q) :
    ∃ x, First G σ k L (C j i) x := by
  obtain ⟨i',x,bx,lx,e⟩ := next_tag d h hc hj'
  let P := fun z => k ≤ r σ z ∧ (sees G z (C j i) ∨ sees G z (C j' i'))
  obtain ⟨z,hz,zm⟩ := Finset.exists_min_image (Finset.univ.filter P) (r σ)
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, bx,.inr e⟩⟩
  have hz' := (Finset.mem_filter.mp hz).2
  have zl := (zm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bx,.inr e⟩)).trans_lt lx
  have none : ∀ y, k ≤ r σ y → r σ y < r σ z →
      ¬(sees G y (C j i) ∨ sees G y (C j' i')) :=
    fun y by' ly hy => ly.not_ge (zm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by',hy⟩))
  refine ⟨z,hz'.1,zl,?_,fun y b l e => none y b l (.inl e)⟩
  rcases hz'.2 with e|e
  · exact e
  apply d.dom _ _ l i i' z (zl.trans_le d.cut) _ e
  intro y hy
  rcases lt_or_ge (r σ y) k with b|b
  · exact (h.2 j hj i y b).trans (h.2 j' hj' i' y b).symm
  · exact iff_of_false (fun e => none y b hy (.inl e)) (fun e => none y b hy (.inr e))

theorem first_order (d : Family G σ p w t L C)
    (h : Common G σ C S k K)
    {j j' : Fin m} (hj : j ∈ S) (hj' : j' ∈ S) (l : j < j')
    {i i' : Fin q} (f : First G σ k L (C j i) x) (g : First G σ k L (C j' i') y) :
    r σ x ≤ r σ y := by
  by_contra! lt
  apply f.2.2.2 y g.1 lt
  apply d.dom _ _ l i i' y (g.2.1.trans_le d.cut) _ g.2.2.1
  intro z hz
  rcases lt_or_ge (r σ z) k with b|b
  · exact (h.2 j hj i z b).trans (h.2 j' hj' i' z b).symm
  · exact iff_of_false (f.2.2.2 _ b (hz.trans lt)) (g.2.2.2 _ b hz)

end TwinWidthI.MinorFree.LexProof

/- Intervals on the ancestor path supply connected sets for joining groups. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}
def trunk (σ : V ≃ Fin n) (p : V → V) (w : V) (k L : ℕ) : Set V :=
  {x | anc σ p x w ∧ k ≤ r σ x ∧ r σ x < L}

theorem trunkLink (d : IsDFSOrder G σ p) (w : V) (k L : ℕ) : link G (trunk σ p w k L) := by
  by_cases h : (trunk σ p w k L).Nonempty
  · obtain ⟨z,b⟩ := h
    obtain ⟨u,hu,hm⟩ := Finset.exists_min_image
      (Finset.univ.filter fun u => u ∈ trunk σ p w k L) (r σ)
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
    have u0 := (Finset.mem_filter.mp hu).2
    have au : ∀ x ∈ trunk σ p w k L, anc σ p u x := fun x hx =>
      u0.1.seg (hm x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)) hx.1.1
    refine link_par d au ?_
    intro x hx i
    obtain ⟨k,e⟩ := pare d (Nat.zero_le _ |>.trans_lt i)
    exact ⟨(edge d e k.le).tr hx.1,u0.2.1.trans ((au x hx).2 x i le_rfl), k.trans hx.2.2⟩
  exact fun _ _ x hx => (h ⟨x,hx⟩).elim

def Extract (G : SimpleGraph V) (σ : V ≃ Fin n) (C : Fin m → Fin q → Set V)
    (S : Finset (Fin m)) (s k L : ℕ) : Prop :=
  ∃ A : Finset (Fin m), A ⊆ S ∧ A.card = s ∧ ∃ U : Fin m → Set V,
    (∀ j ∈ A, link G (U j) ∧ (∀ x ∈ U j, k ≤ r σ x ∧ r σ x < L) ∧
      ∀ i, touch G (U j) (C j i)) ∧ ∀ j ∈ A, ∀ j' ∈ A, j ≠ j' → Disjoint (U j) (U j')

theorem extend {T : Finset (Fin m)} {s u : ℕ} {j : Fin m} {U : Set V}
    (sub : T ⊆ S) (hj : j ∈ S) (out : j ∉ T)
    (ku : k ≤ u) (hu : u ≤ L) (conn : link G U) (rng : ∀ x ∈ U, k ≤ r σ x ∧ r σ x < u)
    (hits : ∀ i, touch G U (C j i))
    (h : Extract G σ C T s u L) : Extract G σ C S (s+1) k L := by
  obtain ⟨A,ha,ca,F,hf,df⟩ := h
  have nj : j ∉ A := fun i => out (ha i)
  let B := Function.update F j U
  have atj : B j = U := Function.update_self _ _ _
  have off : ∀ a ∈ A, B a = F a := fun a i =>
    Function.update_of_ne (show a ≠ j from fun e => nj (e ▸ i)) _ _
  have dis : ∀ a ∈ A, Disjoint (B j) (B a) := by
    intro a i
    rw [atj,off _ i,Set.disjoint_left]
    exact fun x l m => (rng x l).2.not_ge ((hf _ i).2.1 x m).1
  refine ⟨insert j A,Finset.insert_subset hj (ha.trans sub),
    by rw [Finset.card_insert_of_notMem nj,ca],B,?_,?_⟩
  · intro a i
    rcases Finset.mem_insert.mp i with rfl|i
    · rw [atj]
      exact ⟨conn,fun x l => ⟨(rng _ l).1,(rng _ l).2.trans_le hu⟩, hits⟩
    rw [off _ i]
    obtain ⟨c,f,g⟩ := hf a i
    exact ⟨c,fun x l => ⟨ku.trans (f x l).1,(f x l).2⟩,g⟩
  · intro a i b l e
    rcases Finset.mem_insert.mp i with rfl|i <;> rcases Finset.mem_insert.mp l with rfl|l
    · exact (e rfl).elim
    · exact dis _ l
    · exact (dis _ (by assumption)).symm
    · rw [off _ i,off _ l]
      exact df _ i _ l e

theorem two_halves {N : ℕ} (hs : 2*N+1 ≤ S.card) :
    ∃ j ∈ S, ∃ T ⊆ S, ∃ U ⊆ S, T.card = N ∧ U.card = N ∧
      (∀ a ∈ T, j < a) ∧ (∀ a ∈ T, ∀ b ∈ U, a < b) ∧ j ∉ U := by
  let f := S.orderEmbOfCardLe hs
  let a := fun i : Fin N => f ⟨i.val+1,by omega⟩
  let b := fun i : Fin N => f ⟨i.val+1+N,by omega⟩
  have mem : ∀ i, f i ∈ S := fun i => Finset.orderEmbOfCardLe_mem _ _ _
  have injA : Function.Injective a := fun i j e =>
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val (f.injective e)))
  have injB : Function.Injective b := fun i j e =>
    Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel (congrArg Fin.val (f.injective e))))
  refine ⟨f 0,mem _,Finset.univ.image a,?_,Finset.univ.image b,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.image_subset_iff.mpr fun _ _ => mem _
  · exact Finset.image_subset_iff.mpr fun _ _ => mem _
  · rw [Finset.card_image_of_injective _ injA,Finset.card_univ,Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ injB,Finset.card_univ,Fintype.card_fin]
  · intro i hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact f.strictMono (show 0 < (⟨i.val+1,by omega⟩ : Fin (2*N+1)) by rw [Fin.lt_def]; dsimp; omega)
  · intro i hi j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    exact f.strictMono (show (⟨i.val+1,by omega⟩ : Fin (2*N+1)) < ⟨j.val+1+N,by omega⟩ by
      rw [Fin.lt_def]; dsimp; omega)
  · intro e
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp e
    have eq := congrArg Fin.val (f.injective e)
    simp at eq

end TwinWidthI.MinorFree.LexProof

/- Halving argument. The prefix either gains a common neighbor or yields a disjoint connector. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}
def needed (t : ℕ) : ℕ → ℕ
  | 0 => t
  | d+1 => 2 * needed t d + 1

theorem needed_lb (t d : ℕ) : t ≤ needed t d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [needed];omega

theorem minimal {T : Set V} (bx : k ≤ r σ x) (lx : r σ x < L) (e : sees G x T) :
    ∃ z, First G σ k L T z ∧ r σ z ≤ r σ x := by
  obtain ⟨z,hz,zm⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z => k ≤ r σ z ∧ sees G z T) (r σ)
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bx,e⟩⟩
  have zx := zm x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bx,e⟩)
  obtain ⟨lo,ee⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨z,⟨lo,zx.trans_lt lx,ee,fun y i l e =>
    l.not_ge (zm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,e⟩))⟩,zx⟩

theorem Extract.mono {T : Finset (Fin m)} {s u : ℕ} (sub : T ⊆ S) (ku : k ≤ u)
    (h : Extract G σ C T s u L) : Extract G σ C S s k L := by
  obtain ⟨A,hs,ca,F,hf,df⟩ := h
  exact ⟨A,hs.trans sub,ca,F, fun j hj => ⟨(hf j hj).1,
    fun x i => ⟨ku.trans ((hf j hj).2.1 x i).1,((hf j hj).2.1 x i).2⟩,
      (hf j hj).2.2⟩,df⟩

set_option maxHeartbeats 800000 in
theorem extract (d : Family G σ p w t L C) {s : ℕ} (depth : ℕ) (kl : k ≤ L)
    (hs : needed t depth ≤ S.card) (h : Common G σ C S k K)
    (cnt : s + t ≤ K.card + depth) : Extract G σ C S s k L := by
  induction depth generalizing k S K s with
  | zero =>
    have hc := small d kl hs h
    omega
  | succ depth ih =>
    have hc := small d kl ((needed_lb t _).trans hs) h
    cases s with
    | zero => exact ⟨∅,by simp⟩
    | succ s =>
      rw [needed] at hs
      obtain ⟨j,hj,T,ts,U,us,nt,nu,jt,tu,ju⟩ := two_halves hs
      have n := needed_lb t depth
      obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      choose f hf using first_of_later d h hc hj (ts hl) (jt _ hl)
      obtain ⟨a,_,mx⟩ := Finset.exists_max_image Finset.univ (fun i => r σ (f i))
        ⟨⟨0,d.qt⟩,Finset.mem_univ _⟩
      let z := f a
      have fz : First G σ k L (C j a) z := hf a
      have kz := fz.1
      have zl := fz.2.1
      by_cases hit : ∃ b ∈ U, ∃ i x, k ≤ r σ x ∧ r σ x ≤ r σ z ∧ sees G x (C b i)
      · obtain ⟨b,hb,i,x,kx,xz,ex⟩ := hit
        obtain ⟨y,fy,yx⟩ := minimal kx (xz.trans_lt zl) ex
        have uniform : ∀ c ∈ T, ∀ i, First G σ k L (C c i) z := by
          intro c cc i'
          obtain ⟨u,fu⟩ := first_of_later d h hc (ts cc) (us hb) (tu _ cc _ hb) i'
          have zu := first_order d h hj (ts cc) (jt _ cc) fz fu
          have uy := first_order d h (ts cc) (us hb) (tu _ cc _ hb) fu fy
          have eq := req (le_antisymm zu (uy.trans (yx.trans xz)))
          exact eq.symm ▸ fu
        have nz : z ∉ K := fun i => kz.not_gt (h.1 _ i)
        have h' : Common G σ C T (r σ z+1) (insert z K) := by
          constructor
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact Nat.lt_succ_self _
            · exact (h.1 _ hx).trans_le (kz.trans (Nat.le_succ _))
          intro c cc i' x lx
          rw [Finset.mem_insert]
          rcases lt_or_ge (r σ x) k with i|i
          · rw [h.2 _ (ts cc) i' x i, or_iff_right (show x ≠ z from
              fun e => i.not_ge (e.symm ▸ kz))]
          by_cases e : x = z
          · exact iff_of_true (e.symm ▸ (uniform _ cc i').2.2.1) (.inl e)
          have ne : r σ x ≠ r σ z := fun e' => e (req e')
          exact iff_of_false ((uniform _ cc i').2.2.2 x i (by omega))
            (fun l => l.elim e fun mem => i.not_gt (h.1 _ mem))
        apply Extract.mono ts (kz.trans (Nat.le_succ _))
        apply ih zl (le_of_eq nt.symm) h'
        rw [Finset.card_insert_of_notMem nz]
        omega
      · have h' : Common G σ C U (r σ z+1) K := by
          refine ⟨fun x hx => (h.1 _ hx).trans_le (kz.trans (Nat.le_succ _)),?_⟩
          intro c cc i' x lx
          rcases lt_or_ge (r σ x) k with i|i
          · exact h.2 _ (us cc) i' x i
          exact iff_of_false (fun e => hit ⟨c,cc,i',x,i,Nat.le_of_lt_succ lx,e⟩)
            (fun mem => i.not_gt (h.1 _ mem))
        refine extend (U := trunk σ p w k (r σ z+1)) us hj ju (kz.trans (Nat.le_succ _)) zl
          (trunkLink d.dfs _ _ _) (fun _ hh => hh.2) ?_ (ih zl (le_of_eq nu.symm) h' (by omega))
        intro i
        obtain ⟨x,hx,e⟩ := (hf i).2.2.1
        have wx := d.under j i x hx
        have fw := (hf i).2.1.le.trans d.cut
        have fx := edge d.dfs e (fw.trans wx.2.le)
        exact ⟨f i,⟨fx.seg fw wx.2.le,(hf i).1,Nat.lt_succ_of_le (mx i (Finset.mem_univ _))⟩,x,hx,e⟩

end TwinWidthI.MinorFree.LexProof

/- Turn the connectors into disjoint branch sets and combine them with the later row blocks. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}
def bundle (C : Fin q → Set V) (U : Set V) : Set V := {x | x ∈ U ∨ ∃ i, x ∈ C i}

theorem bundleLink {U : Set V} {F : Fin q → Set V} (hu : link G U) (q0 : 0 < q)
    (hc : ∀ i, link G (F i)) (ht : ∀ i, touch G U (F i)) : link G (bundle F U) := by
  obtain ⟨a,ha,_⟩ := ht ⟨0,q0⟩
  intro P h x hx y hy
  have base : ∀ x ∈ U, P x ↔ P a :=
    fun x hx => hu P (h.sub fun _ i => .inl i) x hx a ha
  have via : ∀ x ∈ bundle F U, P x ↔ P a := by
    rintro x (i|⟨j,i⟩)
    · exact base _ i
    obtain ⟨u,l,v,r,e⟩ := ht j
    exact (hc j P (h.sub fun _ i => .inr ⟨j,i⟩) x i v r).trans
      ((h v (.inr ⟨j,r⟩) u (.inl l) e.symm).trans (base u l))
  exact (via x hx).trans (via y hy).symm

theorem largeFamily (d : Family G σ p w t L C) (size : needed t (2*t) ≤ m)
    (A : Fin t → Set V)
    (ra : ∀ i, ∀ x ∈ A i, L ≤ r σ x ∧ r σ x ≤ r σ w)
    (aa : Pairwise fun i j => Disjoint (A i) (A j))
    (la : ∀ i, link G (A i))
    (hits : ∀ i j, ∃ l, touch G (A i) (C j l)) : False := by
  obtain ⟨B,_,cb,U,hu,du⟩ := extract (S := Finset.univ) (K := ∅) (k := 0) (s := t)
    d (2*t) (Nat.zero_le L) (by simpa using size)
    ⟨by simp,fun _ _ _ _ i => (Nat.not_lt_zero _ i).elim⟩ (by omega)
  let f := B.orderEmbOfFin cb
  have hf : ∀ i, f i ∈ B := fun i => Finset.orderEmbOfFin_mem _ _ _
  refine d.nom (biclique A (fun j => bundle (C (f j)) (U (f j))) la
    (fun j => bundleLink (hu _ (hf j)).1 d.qt (d.conn _) (hu _ (hf j)).2.2) aa ?_ ?_ ?_)
  · intro i j ne
    rw [Set.disjoint_left]
    rintro x (l|⟨a,l⟩) (k|⟨b,k⟩)
    · exact Set.disjoint_left.mp (du _ (hf i) _ (hf j) (f.injective.ne ne)) l k
    · exact ((hu _ (hf i)).2.1 x l).2.not_ge (d.cut.trans (d.under _ _ _ k).2.le)
    · exact ((hu _ (hf j)).2.1 x k).2.not_ge (d.cut.trans (d.under _ _ _ l).2.le)
    · exact Set.disjoint_left.mp (d.sep _ _ (f.injective.ne ne) _ _) l k
  · intro i j
    rw [Set.disjoint_left]
    rintro x hx (k|⟨b,k⟩)
    · exact ((hu _ (hf j)).2.1 x k).2.not_ge (ra i _ hx).1
    · exact (d.under _ _ _ k).2.not_ge (ra i _ hx).2
  · intro i j
    obtain ⟨l,x,hx,y,hy,e⟩ := hits i (f j)
    exact ⟨x,hx,y,.inr ⟨l,hy⟩,e⟩

end TwinWidthI.MinorFree.LexProof

/- A crowded span yields pairwise separated groups of sibling cones by skipping alternate indices. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}
variable {Y : Fin m → Fin q → V} {A : Fin t → Set V} {v : Fin m → V} {u : V}

structure Scene (G : SimpleGraph V) (σ : V ≃ Fin n) (p : V → V) (u : V)
    (L : ℕ) (Y : Fin m → Fin q → V) (A : Fin t → Set V) : Prop where
  lex : IsLexDFSOrder G σ p
  nom : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G
  qt : 0 < q
  cut : L ≤ r σ u
  ord : ∀ j j', j < j' → ∀ i i', r σ (Y j i) < r σ (Y j' i')
  above : ∀ j i, anc σ p u (Y j i)
  tags : ∀ j, ∃ f : Fin t → V, Function.Injective f ∧
    ∀ l, r σ (f l) < L ∧ ∃ i, G.Adj (f l) (Y j i)
  ra : ∀ i, ∀ x ∈ A i, L ≤ r σ x ∧ r σ x < r σ u
  aa : Pairwise fun i j => Disjoint (A i) (A j)
  la : ∀ i, link G (A i)
  hits : ∀ i j, ∃ l, ∃ x ∈ A i, G.Adj x (Y j l)

abbrev num (t : ℕ) := needed t (2*t)

theorem spread (d : Scene G σ p u L Y A) (ht : ∀ j, topOf σ p (Y j) (v j))
    (hm : t * (2 * num t) ≤ m) (pt : 0 < t) :
    ∃ w, ∃ J : Fin (2 * num t + 1) ↪o Fin m, ∀ j, w ∈ span σ p (Y (J j)) (v (J j)) := by
  letI : Nonempty (Fin q) := ⟨⟨0,d.qt⟩⟩
  by_cases hi : ∃ w, 2 * num t + 1 ≤
      (Finset.univ.filter fun j => w ∈ span σ p (Y j) (v j)).card
  · obtain ⟨w,hw⟩ := hi
    refine ⟨w,Finset.orderEmbOfCardLe _ hw, fun j => ?_⟩
    exact (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hw j)).2
  have nb : 0 < num t := pt.trans_le (needed_lb _ _)
  obtain ⟨B,_,cb,hb⟩ := pack σ p Y v ht (2*num t) t (by omega) Finset.univ
    (by simpa using hm) (fun w => Nat.le_of_lt_succ (lt_of_not_ge fun l => hi ⟨w,l⟩))
  let f := B.orderEmbOfFin cb
  have hf : ∀ i, f i ∈ B := fun i => Finset.orderEmbOfFin_mem _ _ _
  exfalso
  refine d.nom (biclique A (fun j => span σ p (Y (f j)) (v (f j))) d.la
    (fun _ => link_span d.lex.1 _ _) d.aa
    (fun i j ne => hb _ (hf i) _ (hf j) (f.injective.ne ne)) ?_ ?_)
  · intro i j
    rw [Set.disjoint_left]
    intro x hx h
    exact (d.ra i _ hx).2.not_ge (((ht (f j)).2 _ (d.above _)).trans h.1.1)
  · intro i j
    obtain ⟨l,x,hx,e⟩ := d.hits i (f j)
    exact ⟨x,hx,_,(ht _).mem l,e⟩

theorem scene_cones (d : Scene G σ p u L Y A) (ht : ∀ j, topOf σ p (Y j) (v j))
    (J : Fin (2*num t+1) ↪o Fin m) (hw : ∀ j, w ∈ span σ p (Y (J j)) (v (J j))) :
    ∃ (f : Fin (num t) → Fin m) (c : Fin (num t) → Fin q → V),
      (∀ j i, p (c j i) = w ∧ r σ w < r σ (c j i) ∧ anc σ p (c j i) (Y (f j) i)) ∧
      ∀ j j', j < j' → ∀ i i', r σ (c j i) < r σ (c j' i') := by
  let ind := fun j : Fin (num t) => (⟨2*j.val+1,by omega⟩ : Fin (2*num t+1))
  let f := fun j => J (ind j)
  obtain ⟨i₀,h₀⟩ := (hw 0).2
  obtain ⟨i₁,h₁⟩ := (hw (Fin.last (2*num t))).2
  have desc : ∀ j i, ∃ c, p c = w ∧ r σ w < r σ c ∧ anc σ p c (Y (f j) i) := by
    intro j i
    have l := h₀.1.trans_lt (d.ord _ _ (J.strictMono (show 0 < ind j by
      rw [Fin.lt_def];dsimp [ind];omega)) i₀ i)
    have b := d.ord _ _ (J.strictMono (show ind j < Fin.last (2*num t) by
      rw [Fin.lt_def];dsimp [ind];omega)) i i₁
    exact child d.lex.1 (h₁.seg l.le b.le) l
  choose c hc using desc
  refine ⟨f,c,hc,?_⟩
  intro j j' l i i'
  let mid : Fin (2*num t+1) := ⟨2*j.val+2,by omega⟩
  have l1 := J.strictMono (show ind j < mid by rw [Fin.lt_def];dsimp [ind,mid];omega)
  have l2 := J.strictMono (show mid < ind j' by rw [Fin.lt_def];dsimp [ind,mid];omega)
  apply lt_of_le_of_lt (hc j i).2.2.1
  by_contra! h
  have sub : ∀ k, anc σ p (c j' i') (Y (J mid) k) :=
    fun k => (hc j' i').2.2.seg (h.trans (d.ord _ _ l1 i k).le) (d.ord _ _ l2 k i').le
  exact (hc j' i').2.1.not_ge (((ht _).2 _ sub).trans (hw mid).1.1)

end TwinWidthI.MinorFree.LexProof

/- Assemble the two alternatives and bound the number of groups required. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {m q t L k : ℕ} {C : Fin m → Fin q → Set V}
    {S : Finset (Fin m)} {K : Finset V}
abbrev cap (t : ℕ) := 2 ^ (4*t+1)

theorem needed_formula (t d : ℕ) : needed t d + 1 = (t+1) * 2^d := by
  induction d with
  | zero => simp [needed]
  | succ d ih =>
    rw [needed,pow_succ,←mul_assoc,←ih]
    omega

theorem enough (t : ℕ) : t * (2*num t) ≤ cap t := by
  have bound : num t ≤ 2 ^ (3*t) := by
    have a := needed_formula t (2*t)
    have p : t+1 ≤ 2^t := Nat.lt_two_pow_self
    unfold num
    apply le_trans (Nat.le_succ _)
    rw [Nat.succ_eq_add_one,a,show 3*t = t+2*t by omega,pow_add]
    exact Nat.mul_le_mul_right _ p
  have e : cap t = 2^t * (2 * 2^(3*t)) := by
    unfold cap
    rw [←pow_succ',←pow_add]
    congr 1
    omega
  rw [e]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _ bound)

theorem impossible {A : Fin t → Set V} {Y : Fin (cap t) → Fin q → V} {u : V}
    (d : Scene G σ p u L Y A) (pt : 0 < t) : False := by
  choose v ht using fun j => mkTop (d.above j)
  obtain ⟨w,J,hw⟩ := spread d ht (enough t) pt
  have uw := ((ht (J 0)).2 _ (d.above _)).trans (hw 0).1.1
  obtain ⟨f,c,hc,ho⟩ := scene_cones d ht J hw
  let C := fun j i => cone σ p (c j i)
  have fam : Family G σ p w t L C := by
    refine ⟨d.lex.1,d.nom,d.qt,d.cut.trans uw,?_,?_,fun _ _ => link_cone d.lex.1 _,?_,?_⟩
    · intro j l h i i'
      exact coneLex d.lex (hc j i).1 (hc j i).2.1 (hc l i').1 (ho _ _ h i i').le
    · intro j l h i i'
      refine separate (hc j i).1 (hc j i).2.1 (hc l i').1 (hc l i').2.1 ?_
      rcases lt_or_gt_of_ne h with a|a
      · exact fun e => (ho _ _ a i i').ne (congrArg (r σ) e)
      · exact fun e => (ho _ _ a i' i).ne (congrArg (r σ) e.symm)
    · intro j i x (hx : anc σ p (c j i) x)
      have l := (hc j i).2.1
      have e := (pare d.lex.1 (Nat.zero_le _ |>.trans_lt l)).2
      rw [(hc j i).1] at e
      exact ⟨(edge d.lex.1 e l.le).tr hx,l.trans_le hx.1⟩
    · intro j
      obtain ⟨a,ha,ta⟩ := d.tags (f j)
      refine ⟨a,ha,fun l => ?_⟩
      obtain ⟨b,i,e⟩ := ta l
      exact ⟨b,i,_,(hc j i).2.2,e⟩
  refine largeFamily fam le_rfl A
    (fun i x h => ⟨(d.ra i _ h).1,(d.ra i _ h).2.le.trans uw⟩) d.aa d.la ?_
  intro i j
  obtain ⟨l,x,hx,e⟩ := d.hits i (f j)
  exact ⟨l,x,hx,_,(hc j l).2.2,e⟩

end TwinWidthI.MinorFree.LexProof

/- Extract oppositely placed halves of the row and column divisions. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {k t : ℕ}
def crosses (G : SimpleGraph V) (σ : V ≃ Fin n) (k : ℕ) : Prop :=
  ∃ (lo hi : Fin k → ℕ) (a b : Fin k → Fin k → V),
    (∀ i j, i < j → hi i ≤ lo j) ∧
    (∀ i j, lo i ≤ r σ (a i j) ∧ r σ (a i j) < hi i ∧ G.Adj (a i j) (b i j)) ∧
    (∀ i j i' j', r σ (a i j) < r σ (b i' j')) ∧
    ∀ j j', j < j' → ∀ i i', r σ (b i j) < r σ (b i' j')

theorem grid_cross (d : HasGridMinor (adjMat G σ) (2*k)) : crosses G σ k := by
  obtain ⟨R,C,hR,hC,h⟩ := d
  let z : Fin (2*k+1) := ⟨k,by omega⟩
  let f := fun i : Fin k => (⟨i.val,by omega⟩ : Fin (2*k))
  let g := fun i : Fin k => (⟨i.val+k,by omega⟩ : Fin (2*k))
  have h' : ∀ i j : Fin (2*k), ∃ a b,
      (R i.castSucc ≤ r σ a ∧ r σ a < R i.succ) ∧
      (C j.castSucc ≤ r σ b ∧ r σ b < C j.succ) ∧ G.Adj a b := by
    intro i j
    obtain ⟨a,ha,b,hb,e⟩ := h i j
    refine ⟨σ.symm a,σ.symm b,?_,?_,?_⟩
    · simpa [r] using (Finset.mem_filter.mp ha).2
    · simpa [r] using (Finset.mem_filter.mp hb).2
    · simpa [adjMat] using e
  suffices aux : ∀ R C : Fin (2*k+1) → ℕ, StrictMono R → StrictMono C → R z ≤ C z →
      (∀ i j : Fin k, ∃ a b,
        (R (f i).castSucc ≤ r σ a ∧ r σ a < R (f i).succ) ∧
        (C (g j).castSucc ≤ r σ b ∧ r σ b < C (g j).succ) ∧ G.Adj a b) → crosses G σ k by
    rcases le_total (R z) (C z) with l|l
    · exact aux R C hR.1 hC.1 l (fun i j => h' (f i) (g j))
    · apply aux C R hC.1 hR.1 l
      intro i j
      obtain ⟨x,y,hx,hy,e⟩ := h' (g j) (f i)
      exact ⟨y,x,hy,hx,e.symm⟩
  intro X Y mx my l hh
  choose a b e using hh
  refine ⟨fun i => X (f i).castSucc, fun i => X (f i).succ, a, b, ?_,
    fun i j => ⟨(e i j).1.1,(e i j).1.2,(e i j).2.2⟩,?_,?_⟩
  · intro i j ij
    apply mx.monotone
    rw [Fin.le_def];dsimp [f];omega
  · intro i j i' j'
    refine (e i j).1.2.trans_le (le_trans (mx.monotone ?_) (le_trans l
      (le_trans (my.monotone ?_) (e i' j').2.1.1)))
    · rw [Fin.le_def];dsimp [f,z];omega
    · rw [Fin.le_def];dsimp [g,z];omega
  · intro j j' jj i i'
    refine (e i j).2.1.2.trans_le (le_trans (my.monotone ?_) (e i' j').2.1.1)
    rw [Fin.le_def];dsimp [g];omega

end TwinWidthI.MinorFree.LexProof

/- Use early rows as neighbor witnesses, later rows as branch sets, and one spare corner edge. -/
namespace TwinWidthI.MinorFree.LexProof
open SimpleGraph
open RobertsonSeymour1986.GM5
open TwinWidthI.GridThm
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {σ : V ≃ Fin n} {p : V → V} {x y z a b c w : V}
variable {k t : ℕ}

theorem no_cross (d : IsLexDFSOrder G σ p)
    (nom : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G)
    (pt : 0 < t) (sk : cap t < k) (h : crosses G σ k) : False := by
  have qt : 2*t < k := by
    have hcap : 4*t+1 < cap t := Nat.lt_two_pow_self
    omega
  obtain ⟨lo,hi,a,b,ord,e,ab,ob⟩ := h
  let I : Fin k := ⟨2*t,qt⟩
  let J : Fin k := ⟨cap t,sk⟩
  let s : Fin k := ⟨t,by omega⟩
  let u := a I J
  let row := fun i : Fin (2*t) => (⟨i.val,by omega⟩ : Fin k)
  let tag := fun i : Fin t => (⟨i.val,by omega⟩ : Fin k)
  let data := fun i : Fin t => (⟨t+i.val,by omega⟩ : Fin k)
  let col := fun j : Fin (cap t) => (⟨j.val,by omega⟩ : Fin k)
  let Y := fun j i => b (row i) (col j)
  let A := fun i => trunk σ p u (lo (data i)) (hi (data i))
  have mono : Monotone lo := by
    intro i j l
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    exact (e i J).1.trans ((e i J).2.1.le.trans (ord i j l))
  have above : ∀ j i, anc σ p u (Y j i) := by
    intro j i
    have h := edge d.1 (e I J).2.2 (ab _ _ _ _).le
    exact h.seg (ab _ _ _ _).le (ob _ _ (show col j < J from j.isLt) _ _).le
  have last : ∀ i, hi (data i) ≤ r σ u := fun i =>
    (ord _ _ (show data i < I by rw [Fin.lt_def]; dsimp [data,I];omega)).trans (e I J).1
  apply impossible (Y := Y) (A := A) (p := p) (σ := σ) (G := G) (L := lo s) (u := u) _ pt
  refine ⟨d,nom,by omega,(mono (show s ≤ I by rw [Fin.le_def];dsimp [s,I];omega)).trans (e I J).1,
    fun j j' l i i' => ob _ _ (show col j < col j' from l) _ _,above,?_,?_,?_,
    fun _ => trunkLink d.1 _ _ _,?_⟩
  · intro j
    refine ⟨fun l => a (tag l) (col j),?_,?_⟩
    · suffices f : StrictMono (fun i => r σ (a (tag i) (col j))) from
        fun _ _ h => f.injective (congrArg (r σ) h)
      intro i i' l
      exact (e (tag i) (col j)).2.1.trans_le
        ((ord _ _ (show tag i < tag i' from l)).trans (e _ _).1)
    · intro l
      exact ⟨(e _ _).2.1.trans_le (ord _ _ (show tag l < s from l.isLt)),
        ⟨l.val,by omega⟩,(e (tag l) (col j)).2.2⟩
  · intro i x hx
    exact ⟨(mono (show s ≤ data i by rw [Fin.le_def];dsimp [s,data];omega)).trans hx.2.1,
      hx.2.2.trans_le (last i)⟩
  · intro i j ne
    rw [Set.disjoint_left]
    intro x hi' hj
    rcases lt_or_gt_of_ne ne with l|l
    · exact hi'.2.2.not_ge ((ord _ _ (show data i < data j by
        rw [Fin.lt_def];dsimp [data];omega)).trans hj.2.1)
    · exact hj.2.2.not_ge ((ord _ _ (show data j < data i by
        rw [Fin.lt_def];dsimp [data];omega)).trans hi'.2.1)
  · intro i j
    have ax := e (data i) (col j)
    have au := ax.2.1.trans_le (last i)
    have an := edge d.1 ax.2.2 (ab _ _ _ _).le
    exact ⟨⟨t+i.val,by omega⟩,a (data i) (col j),
      ⟨an.seg au.le (ab _ _ _ _).le,ax.1,ax.2.1⟩, ax.2.2⟩

theorem conclusion (t : ℕ) (G : SimpleGraph V)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G)
    (hlex : IsLexDFSOrder G σ p) : ¬ HasGridMinor (adjMat G σ) (gMF t) := by
  intro h
  cases t with
  | zero =>
    exact hG ⟨fun _ => ∅, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t =>
    have hsq : cap (t+1) < (cap (t+1)+2)^2 := by nlinarith
    exact no_cross hlex hG (Nat.succ_pos _) hsq (grid_cross h)

end TwinWidthI.MinorFree.LexProof

open TwinWidthI.MinorFree

/-- pp. 3:26–3:29: for a connected `K_t`-minor free graph `G`, the adjacency matrix of `G` in
any Lex-DFS discovery order `σ` has no `g(t)`-grid minor, `g(t) = 2(2^{4t+1}+2)^2`. -/
theorem solution (t : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hG : ¬ RobertsonSeymour1986.GM5.IsMinor (⊤ : SimpleGraph (Fin t)) G)
    {n : ℕ} (σ : V ≃ Fin n) (par : V → V) (hlex : IsLexDFSOrder G σ par) :
    ¬ TwinWidthI.GridThm.HasGridMinor (adjMat G σ) (gMF t) := by
  exact LexProof.conclusion t G hG hlex


