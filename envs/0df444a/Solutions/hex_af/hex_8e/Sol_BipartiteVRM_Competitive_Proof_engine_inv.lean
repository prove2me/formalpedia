-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.engine_inv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:05.672815+00:00
-- url     : https://prove2.me/submissions/fccebfc6-4e6e-47c3-8656-11245ebe367c

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical

namespace BipartiteVRM.Competitive
namespace ENG

/-! ## Generic list lemmas -/

theorem isChain_iff_zip {α : Type*} (R : α → α → Prop) (l : List α) :
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b l =>
      simp only [List.isChain_cons_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons,
        forall_eq_or_imp]
      rw [ih]
      simp

theorem zip_mem {α : Type*} {l : List α} {u v : α} (h : (u, v) ∈ l.zip l.tail) :
    u ∈ l ∧ v ∈ l :=
  ⟨List.of_mem_zip h |>.1, List.mem_of_mem_tail (List.of_mem_zip h |>.2)⟩

theorem zip_fst_unique {α : Type*} {l : List α} (hl : l.Nodup) {a b b' : α}
    (h1 : (a, b) ∈ l.zip l.tail) (h2 : (a, b') ∈ l.zip l.tail) : b = b' := by
  induction l with
  | nil => simp at h1
  | cons x t ih =>
    cases t with
    | nil => simp at h1
    | cons y t' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      have hx : x ∉ y :: t' := (List.nodup_cons.mp hl).1
      have hl' := (List.nodup_cons.mp hl).2
      rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2a, rfl⟩ | h2
      · rfl
      · exact absurd (zip_mem h2).1 hx
      · subst h2a; exact absurd (zip_mem h1).1 hx
      · exact ih hl' h1 h2

theorem zip_snd_unique {α : Type*} {l : List α} (hl : l.Nodup) {a a' b : α}
    (h1 : (a, b) ∈ l.zip l.tail) (h2 : (a', b) ∈ l.zip l.tail) : a = a' := by
  induction l with
  | nil => simp at h1
  | cons x t ih =>
    cases t with
    | nil => simp at h1
    | cons y t' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      have hl' := (List.nodup_cons.mp hl).2
      have hy : y ∉ t' := (List.nodup_cons.mp hl').1
      rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨rfl, h2b⟩ | h2
      · rfl
      · exact absurd (List.of_mem_zip h2).2 hy
      · subst h2b; exact absurd (List.of_mem_zip h1).2 hy
      · exact ih hl' h1 h2

theorem exists_pred {α : Type*} {l : List α} {v : α} (hv : v ∈ l) (hh : l.head? ≠ some v) :
    ∃ u, (u, v) ∈ l.zip l.tail := by
  induction l with
  | nil => simp at hv
  | cons x t ih =>
    have hvx : v ≠ x := by rintro rfl; simp at hh
    have hvt : v ∈ t := by simpa [hvx] using hv
    cases t with
    | nil => simp at hvt
    | cons y t' =>
      by_cases hvy : v = y
      · subst hvy; exact ⟨x, by simp⟩
      · obtain ⟨u, hu⟩ := ih hvt (by simpa using Ne.symm hvy)
        exact ⟨u, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; right; simpa using hu⟩

theorem exists_succ {α : Type*} {l : List α} {v : α} (hv : v ∈ l) (hh : l.getLast? ≠ some v) :
    ∃ w, (v, w) ∈ l.zip l.tail := by
  induction l with
  | nil => simp at hv
  | cons x t ih =>
    cases t with
    | nil => simp at hv; subst hv; simp at hh
    | cons y t' =>
      by_cases hvx : v = x
      · subst hvx; exact ⟨y, by simp⟩
      · have hvt : v ∈ y :: t' := by simpa [hvx] using hv
        have hh' : (y :: t').getLast? ≠ some v := by
          rwa [List.getLast?_cons_cons] at hh
        obtain ⟨w, hw⟩ := ih hvt hh'
        exact ⟨w, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; right; simpa using hw⟩

/-! ## Paths -/

theorem pairEdge_eq_some (u v : Vertex) (e : Edge) :
    pairEdge u v = some e ↔ (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1) := by
  obtain ⟨a, b⟩ := e
  cases u <;> cases v <;> simp [pairEdge, eq_comm, and_comm]

theorem mem_pathEdges (P : List Vertex) (e : Edge) :
    e ∈ pathEdges P ↔ ∃ p ∈ P.zip P.tail, pairEdge p.1 p.2 = some e := by
  simp [pathEdges, List.mem_filterMap]

theorem pathEdges_mem_vert {P : List Vertex} {e : Edge} (he : e ∈ pathEdges P) :
    (Sum.inl e.1 : Vertex) ∈ P ∧ (Sum.inr e.2 : Vertex) ∈ P := by
  obtain ⟨⟨u, v⟩, hp, hpe⟩ := (mem_pathEdges P e).1 he
  have := zip_mem hp
  rcases (pairEdge_eq_some u v e).1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨this.1, this.2⟩
  · exact ⟨this.2, this.1⟩

theorem saturated_inl (M : Matching) (x : ℕ) :
    saturated M (.inl x) ↔ ∃ e ∈ M, e.1 = x := by
  simp [saturated]

theorem saturated_inr (M : Matching) (y : ℕ) :
    saturated M (.inr y) ↔ ∃ e ∈ M, e.2 = y := by
  simp [saturated]

theorem mem_listsUpTo (A : Finset Vertex) (n : ℕ) (P : List Vertex) :
    P ∈ listsUpTo A n ↔ P.length ≤ n ∧ ∀ v ∈ P, v ∈ A := by
  induction n generalizing P with
  | zero => cases P <;> simp [listsUpTo]
  | succ n ih =>
    cases P with
    | nil => simp [listsUpTo]
    | cons v Q =>
      simp only [listsUpTo, Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or,
        Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
        have := (ih b).1 hb
        exact ⟨by omega, ha, this.2⟩
      · rintro ⟨hl, ha, hb⟩
        exact ⟨v, Q, ⟨ha, (ih Q).2 ⟨by omega, hb⟩⟩, rfl, rfl⟩

/-- Every vertex of an augmenting path lies in `A`. -/
theorem augmenting_mem {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (hP : Augmenting A M r P) : ∀ v ∈ P, v ∈ A := by
  obtain ⟨hnd, hhd, -, ⟨s, hls, -⟩, hch, hlen⟩ := hP
  have hz := (isChain_iff_zip _ P).1 hch
  intro v hv
  by_cases hl : P.getLast? = some v
  · have hne : P.head? ≠ some v := by
      rw [hls] at hl; cases hl; rw [hhd]; simp
    obtain ⟨u, hu⟩ := exists_pred hv hne
    exact (hz _ hu).2.1
  · obtain ⟨w, hw⟩ := exists_succ hv hl
    exact (hz _ hw).1

theorem mem_augmentingPaths (A : Finset Vertex) (M : Matching) (r : ℕ) (P : List Vertex) :
    P ∈ augmentingPaths A M r ↔ Augmenting A M r P := by
  unfold augmentingPaths
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro hP
  rw [mem_listsUpTo]
  refine ⟨?_, augmenting_mem hP⟩
  have hsub : P.toFinset ⊆ A := fun v hv => augmenting_mem hP v (List.mem_toFinset.1 hv)
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hP.1).symm
    _ ≤ A.card := Finset.card_le_card hsub

theorem netCost_congr {D D' : Edge → ℝ} (γ : ℝ) (M : Matching) (P : List Vertex)
    (h : ∀ e ∈ pathEdges P, D e = D' e) : netCost D γ M P = netCost D' γ M P := by
  unfold netCost
  rw [Finset.sum_congr rfl (fun e he => h e (Finset.mem_sdiff.1 he).1),
    Finset.sum_congr rfl (fun e he => h e (Finset.mem_inter.1 he).1)]

theorem minimumPaths_congr_D {A : Finset Vertex} {D D' : Edge → ℝ} (γ : ℝ) (M : Matching)
    (r : ℕ) (h : ∀ P ∈ augmentingPaths A M r, netCost D γ M P = netCost D' γ M P) :
    minimumPaths A D γ M r = minimumPaths A D' γ M r := by
  unfold minimumPaths
  apply Finset.filter_congr
  intro P hP
  constructor
  · intro H Q hQ; rw [← h P hP, ← h Q hQ]; exact H Q hQ
  · intro H Q hQ; rw [h P hP, h Q hQ]; exact H Q hQ

theorem minimumPaths_eq_of_aug {A A' : Finset Vertex} (D : Edge → ℝ) (γ : ℝ) (M : Matching)
    (r : ℕ) (h : augmentingPaths A M r = augmentingPaths A' M r) :
    minimumPaths A D γ M r = minimumPaths A' D γ M r := by
  unfold minimumPaths
  simp only [h]

theorem minimumPaths_subset (A : Finset Vertex) (D : Edge → ℝ) (γ : ℝ) (M : Matching) (r : ℕ) :
    minimumPaths A D γ M r ⊆ augmentingPaths A M r := by
  unfold minimumPaths; exact Finset.filter_subset _ _

theorem minimumPaths_nonempty_iff (A : Finset Vertex) (D : Edge → ℝ) (γ : ℝ) (M : Matching)
    (r : ℕ) : (minimumPaths A D γ M r).Nonempty ↔ (augmentingPaths A M r).Nonempty := by
  constructor
  · intro ⟨P, hP⟩; exact ⟨P, minimumPaths_subset A D γ M r hP⟩
  · intro hne
    obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image _ (fun P => netCost D γ M P) hne
    refine ⟨P, ?_⟩
    unfold minimumPaths
    simp only [Finset.mem_filter]
    exact ⟨hP, hmin⟩

end ENG
end BipartiteVRM.Competitive

namespace BipartiteVRM.Competitive
namespace ENG

section AugPath

variable {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}

theorem aug_arc (hP : Augmenting A M r P) {u v : Vertex} (h : (u, v) ∈ P.zip P.tail) :
    residualArc A M u v :=
  (isChain_iff_zip _ P).1 hP.2.2.2.2.1 _ h

theorem arc_inl_inr {u v : Vertex} (h : residualArc A M u v) :
    (∃ x y, u = .inl x ∧ v = .inr y ∧ (x, y) ∉ M) ∨
    (∃ x y, u = .inr y ∧ v = .inl x ∧ (x, y) ∈ M) := by
  obtain ⟨-, -, h⟩ := h
  cases u <;> cases v <;> simp_all

theorem zip_pair_edge (hP : Augmenting A M r P) {u v : Vertex} (h : (u, v) ∈ P.zip P.tail) :
    (∃ x y, u = .inl x ∧ v = .inr y ∧ (x, y) ∈ pathEdges P ∧ (x, y) ∉ M) ∨
    (∃ x y, u = .inr y ∧ v = .inl x ∧ (x, y) ∈ pathEdges P ∧ (x, y) ∈ M) := by
  rcases arc_inl_inr (aug_arc hP h) with ⟨x, y, rfl, rfl, hm⟩ | ⟨x, y, rfl, rfl, hm⟩
  · left; refine ⟨x, y, rfl, rfl, (mem_pathEdges _ _).2 ⟨_, h, by simp [pairEdge]⟩, hm⟩
  · right; refine ⟨x, y, rfl, rfl, (mem_pathEdges _ _).2 ⟨_, h, by simp [pairEdge]⟩, hm⟩

theorem pathEdge_notM (hP : Augmenting A M r P) {e : Edge} (he : e ∈ pathEdges P)
    (hm : e ∉ M) : ((Sum.inl e.1 : Vertex), (Sum.inr e.2 : Vertex)) ∈ P.zip P.tail := by
  obtain ⟨⟨u, v⟩, hp, hpe⟩ := (mem_pathEdges P e).1 he
  rcases (pairEdge_eq_some u v e).1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · have := aug_arc hP hp
    obtain ⟨-, -, h⟩ := this
    exact absurd h hm

theorem pathEdge_M (hP : Augmenting A M r P) {e : Edge} (he : e ∈ pathEdges P)
    (hm : e ∈ M) : ((Sum.inr e.2 : Vertex), (Sum.inl e.1 : Vertex)) ∈ P.zip P.tail := by
  obtain ⟨⟨u, v⟩, hp, hpe⟩ := (mem_pathEdges P e).1 he
  rcases (pairEdge_eq_some u v e).1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := aug_arc hP hp
    obtain ⟨-, -, h⟩ := this
    exact absurd hm h
  · exact hp

theorem aug_head (hP : Augmenting A M r P) : P.head? = some (.inl r) := hP.2.1

theorem aug_inl_mem_inc (hP : Augmenting A M r P) {x : ℕ} (hx : (Sum.inl x : Vertex) ∈ P) :
    x = r ∨ ∃ y, (x, y) ∈ M ∧ (x, y) ∈ pathEdges P := by
  by_cases hh : P.head? = some (.inl x)
  · left; rw [aug_head hP] at hh; simpa using hh.symm
  · right
    obtain ⟨u, hu⟩ := exists_pred hx hh
    rcases zip_pair_edge hP hu with ⟨a, b, -, h2, -⟩ | ⟨a, b, -, h2, hpe, hm⟩
    · cases h2
    · cases h2; exact ⟨b, hm, hpe⟩

theorem aug_inr_mem_inc (hP : Augmenting A M r P) {s : ℕ}
    (hs : P.getLast? = some (.inr s)) {y : ℕ} (hy : (Sum.inr y : Vertex) ∈ P) :
    y = s ∨ ∃ x, (x, y) ∈ M ∧ (x, y) ∈ pathEdges P := by
  by_cases hh : P.getLast? = some (.inr y)
  · left; rw [hs] at hh; simpa using hh.symm
  · right
    obtain ⟨w, hw⟩ := exists_succ hy hh
    rcases zip_pair_edge hP hw with ⟨a, b, h1, -, -⟩ | ⟨a, b, h1, h2, hpe, hm⟩
    · cases h1
    · cases h1; exact ⟨a, hm, hpe⟩

theorem aug_inl_out (hP : Augmenting A M r P) {s : ℕ}
    (hs : P.getLast? = some (.inr s)) {x : ℕ} (hx : (Sum.inl x : Vertex) ∈ P) :
    ∃ y, (x, y) ∈ pathEdges P ∧ (x, y) ∉ M := by
  have hh : P.getLast? ≠ some (.inl x) := by rw [hs]; simp
  obtain ⟨w, hw⟩ := exists_succ hx hh
  rcases zip_pair_edge hP hw with ⟨a, b, h1, -, hpe, hm⟩ | ⟨a, b, h1, -, -⟩
  · cases h1; exact ⟨b, hpe, hm⟩
  · cases h1

theorem aug_inr_in (hP : Augmenting A M r P) {y : ℕ} (hy : (Sum.inr y : Vertex) ∈ P) :
    ∃ x, (x, y) ∈ pathEdges P ∧ (x, y) ∉ M := by
  have hh : P.head? ≠ some (.inr y) := by rw [aug_head hP]; simp
  obtain ⟨u, hu⟩ := exists_pred hy hh
  rcases zip_pair_edge hP hu with ⟨a, b, -, h2, hpe, hm⟩ | ⟨a, b, -, h2, -⟩
  · cases h2; exact ⟨a, hpe, hm⟩
  · cases h2

theorem aug_last_mem {s : ℕ} (hs : P.getLast? = some (.inr s)) : (Sum.inr s : Vertex) ∈ P :=
  List.mem_of_getLast? hs

theorem aug_head_mem (hP : Augmenting A M r P) : (Sum.inl r : Vertex) ∈ P :=
  List.mem_of_head? (aug_head hP)

theorem mem_augment (M : Matching) (P : List Vertex) (e : Edge) :
    e ∈ augment M P ↔ (e ∈ M ∧ e ∉ pathEdges P) ∨ (e ∈ pathEdges P ∧ e ∉ M) := by
  simp [augment]

/-- Augmenting a matching along an augmenting path gives a matching. -/
theorem augment_isMatching {R S : Finset ℕ} (hM : IsMatching R S M) (hP : Augmenting A M r P)
    (hAR : ∀ x, (Sum.inl x : Vertex) ∈ A → x ∈ R) (hAS : ∀ y, (Sum.inr y : Vertex) ∈ A → y ∈ S) :
    IsMatching R S (augment M P) := by
  obtain ⟨hnd, -, hrfree, ⟨s, hls, hsfree⟩, -, -⟩ := id hP
  obtain ⟨hM1, hM2, hM3⟩ := hM
  have hmem := augmenting_mem hP
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases (mem_augment _ _ _).1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hM1 e h
    · have := pathEdges_mem_vert h
      exact ⟨trivial, hAR _ (hmem _ this.1), hAS _ (hmem _ this.2)⟩
  · -- requests
    have key : ∀ e ∈ M, e ∉ pathEdges P → ∀ e' ∈ pathEdges P, e' ∉ M → e.1 = e'.1 → False := by
      intro e he hep e' he' hem' h1
      have hz := pathEdge_notM hP he' hem'
      have hx : (Sum.inl e.1 : Vertex) ∈ P := by rw [h1]; exact (zip_mem hz).1
      rcases aug_inl_mem_inc hP hx with h | ⟨y, hy, hyp⟩
      · exact hrfree ((saturated_inl _ _).2 ⟨e, he, h⟩)
      · have : e = (e.1, y) := hM2 e he _ hy rfl
        rw [this] at hep; exact hep hyp
    intro e he e' he' h1
    rcases (mem_augment _ _ _).1 he with ⟨h, hn⟩ | ⟨h, hn⟩ <;>
      rcases (mem_augment _ _ _).1 he' with ⟨h', hn'⟩ | ⟨h', hn'⟩
    · exact hM2 e h e' h' h1
    · exact (key e h hn e' h' hn' h1).elim
    · exact (key e' h' hn' e h hn h1.symm).elim
    · have z1 := pathEdge_notM hP h hn
      have z2 := pathEdge_notM hP h' hn'
      rw [h1] at z1
      have := zip_fst_unique hnd z1 z2
      simp only [Sum.inr.injEq] at this
      exact Prod.ext h1 this
  · have key : ∀ e ∈ M, e ∉ pathEdges P → ∀ e' ∈ pathEdges P, e' ∉ M → e.2 = e'.2 → False := by
      intro e he hep e' he' hem' h1
      have hz := pathEdge_notM hP he' hem'
      have hy : (Sum.inr e.2 : Vertex) ∈ P := by rw [h1]; exact (zip_mem hz).2
      rcases aug_inr_mem_inc hP hls hy with h | ⟨x, hx, hxp⟩
      · exact hsfree ((saturated_inr _ _).2 ⟨e, he, h⟩)
      · have : e = (x, e.2) := hM3 e he _ hx rfl
        rw [this] at hep; exact hep hxp
    intro e he e' he' h1
    rcases (mem_augment _ _ _).1 he with ⟨h, hn⟩ | ⟨h, hn⟩ <;>
      rcases (mem_augment _ _ _).1 he' with ⟨h', hn'⟩ | ⟨h', hn'⟩
    · exact hM3 e h e' h' h1
    · exact (key e h hn e' h' hn' h1).elim
    · exact (key e' h' hn' e h hn h1.symm).elim
    · have z1 := pathEdge_notM hP h hn
      have z2 := pathEdge_notM hP h' hn'
      rw [h1] at z1
      have := zip_snd_unique hnd z1 z2
      simp only [Sum.inl.injEq] at this
      exact Prod.ext this h1

theorem augment_endpoints (hP : Augmenting A M r P)
    (hMA : ∀ e ∈ M, (Sum.inl e.1 : Vertex) ∈ A ∧ (Sum.inr e.2 : Vertex) ∈ A) :
    ∀ e ∈ augment M P, (Sum.inl e.1 : Vertex) ∈ A ∧ (Sum.inr e.2 : Vertex) ∈ A := by
  intro e he
  rcases (mem_augment _ _ _).1 he with ⟨h, -⟩ | ⟨h, -⟩
  · exact hMA e h
  · have := pathEdges_mem_vert h
    exact ⟨augmenting_mem hP _ this.1, augmenting_mem hP _ this.2⟩

theorem saturated_augment (hP : Augmenting A M r P) {s : ℕ}
    (hs : P.getLast? = some (.inr s)) (v : Vertex) :
    saturated (augment M P) v ↔ saturated M v ∨ v = .inl r ∨ v = .inr s := by
  -- vertices of P are saturated in the augmented matching
  have hPsat : ∀ w ∈ P, saturated (augment M P) w := by
    intro w hw
    cases w with
    | inl x =>
      obtain ⟨y, hy, hym⟩ := aug_inl_out hP hs hw
      exact (saturated_inl _ _).2 ⟨(x, y), (mem_augment _ _ _).2 (Or.inr ⟨hy, hym⟩), rfl⟩
    | inr y =>
      obtain ⟨x, hx, hxm⟩ := aug_inr_in hP hw
      exact (saturated_inr _ _).2 ⟨(x, y), (mem_augment _ _ _).2 (Or.inr ⟨hx, hxm⟩), rfl⟩
  constructor
  · intro h
    cases v with
    | inl x =>
      obtain ⟨e, he, rfl⟩ := (saturated_inl _ _).1 h
      rcases (mem_augment _ _ _).1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ((saturated_inl _ _).2 ⟨e, h1, rfl⟩)
      · rcases aug_inl_mem_inc hP (pathEdges_mem_vert h1).1 with h2 | ⟨y, hy, -⟩
        · right; left; rw [h2]
        · exact Or.inl ((saturated_inl _ _).2 ⟨_, hy, rfl⟩)
    | inr y =>
      obtain ⟨e, he, rfl⟩ := (saturated_inr _ _).1 h
      rcases (mem_augment _ _ _).1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ((saturated_inr _ _).2 ⟨e, h1, rfl⟩)
      · rcases aug_inr_mem_inc hP hs (pathEdges_mem_vert h1).2 with h2 | ⟨x, hx, -⟩
        · right; right; rw [h2]
        · exact Or.inl ((saturated_inr _ _).2 ⟨_, hx, rfl⟩)
  · rintro (h | rfl | rfl)
    · cases v with
      | inl x =>
        obtain ⟨e, he, rfl⟩ := (saturated_inl _ _).1 h
        by_cases hep : e ∈ pathEdges P
        · exact hPsat _ (pathEdges_mem_vert hep).1
        · exact (saturated_inl _ _).2 ⟨e, (mem_augment _ _ _).2 (Or.inl ⟨he, hep⟩), rfl⟩
      | inr y =>
        obtain ⟨e, he, rfl⟩ := (saturated_inr _ _).1 h
        by_cases hep : e ∈ pathEdges P
        · exact hPsat _ (pathEdges_mem_vert hep).2
        · exact (saturated_inr _ _).2 ⟨e, (mem_augment _ _ _).2 (Or.inl ⟨he, hep⟩), rfl⟩
    · exact hPsat _ (aug_head_mem hP)
    · exact hPsat _ (aug_last_mem hs)

/-- Inserting a free request does not change the augmenting paths of another request. -/
theorem augmentingPaths_insert {r0 : ℕ} (hr0 : ¬ saturated M (.inl r0)) (hne : r ≠ r0) :
    augmentingPaths (insert (.inl r0) A) M r = augmentingPaths A M r := by
  ext Q
  rw [mem_augmentingPaths, mem_augmentingPaths]
  constructor
  · intro hQ
    have hnot : (Sum.inl r0 : Vertex) ∉ Q := by
      intro hm
      have hh : Q.head? ≠ some (.inl r0) := by
        rw [aug_head hQ]; simpa using hne
      obtain ⟨u, hu⟩ := exists_pred hm hh
      rcases zip_pair_edge hQ hu with ⟨a, b, -, h2, -⟩ | ⟨a, b, -, h2, -, hm'⟩
      · cases h2
      · cases h2; exact hr0 ((saturated_inl _ _).2 ⟨_, hm', rfl⟩)
    obtain ⟨h1, h2, h3, h4, hch, h6⟩ := hQ
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [isChain_iff_zip] at hch ⊢
    intro p hp
    obtain ⟨hu, hv, hm⟩ := hch p hp
    have hz := zip_mem hp
    refine ⟨?_, ?_, hm⟩
    · rcases Finset.mem_insert.1 hu with h | h
      · exact absurd (h ▸ hz.1) hnot
      · exact h
    · rcases Finset.mem_insert.1 hv with h | h
      · exact absurd (h ▸ hz.2) hnot
      · exact h
  · intro hQ
    obtain ⟨h1, h2, h3, h4, hch, h6⟩ := hQ
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [isChain_iff_zip] at hch ⊢
    intro p hp
    obtain ⟨hu, hv, hm⟩ := hch p hp
    exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, hm⟩

end AugPath

end ENG
end BipartiteVRM.Competitive

namespace BipartiteVRM.Competitive
namespace ENG

/-! ## Views -/

def DataAgree {X : Type*} [MetricSpace X] (I : Input X) (b : View) : Prop :=
  (∀ v ∈ b.inserted, I.arrival v ≤ b.clock ∧ b.arrival v = I.arrival v) ∧
  (∀ u ∈ b.inserted, ∀ v ∈ b.inserted, b.distance u v = dist (I.location u) (I.location v))

def Rev {X : Type*} [MetricSpace X] (I : Input X) (b : View) : Prop :=
  (∀ v ∈ b.visible, v ∈ I.items ∧ I.arrival v ≤ b.clock ∧ b.arrival v = I.arrival v) ∧
  (∀ u ∈ b.visible, ∀ v ∈ b.visible, b.distance u v = dist (I.location u) (I.location v))

def Inv {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) : Prop :=
  StateValid I b ∧ CacheValid γ b ∧ DataAgree I b

theorem mem_freeRequests (b : View) (r : ℕ) :
    r ∈ b.freeRequests ↔ (Sum.inl r : Vertex) ∈ b.inserted ∧ ¬ saturated b.off (.inl r) := by
  unfold View.freeRequests
  simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨v, hv, hv2⟩
    cases v with
    | inl x =>
      simp only at hv2
      split_ifs at hv2 with hs
      cases hv2; exact ⟨hv, hs⟩
    | inr y => simp at hv2
  · rintro ⟨hv, hs⟩
    exact ⟨.inl r, hv, by simp [hs]⟩

theorem mem_arrived {X : Type*} (I : Input X) (t : ℝ) (v : Vertex) :
    v ∈ I.arrived t ↔ v ∈ I.items ∧ I.arrival v ≤ t := by
  unfold Input.arrived; simp

theorem inl_mem_items {X : Type*} (I : Input X) (x : ℕ) :
    (Sum.inl x : Vertex) ∈ I.items ↔ x ∈ I.requests := by
  simp [Input.items]

theorem inr_mem_items {X : Type*} (I : Input X) (y : ℕ) :
    (Sum.inr y : Vertex) ∈ I.items ↔ y ∈ I.servers := by
  simp [Input.items]

theorem edgeTA_eq {X : Type*} [MetricSpace X] {I : Input X} {b : View} (hb : DataAgree I b)
    {e : Edge} (h1 : (Sum.inl e.1 : Vertex) ∈ b.inserted) (h2 : (Sum.inr e.2 : Vertex) ∈ b.inserted) :
    b.edgeTA e = edgeDistance I e := by
  unfold View.edgeTA edgeDistance taDistance
  rw [hb.2 _ h1 _ h2, (hb.1 _ h1).2, (hb.1 _ h2).2]

theorem minimumPaths_edgeTA {X : Type*} [MetricSpace X] {I : Input X} {b : View}
    (hb : DataAgree I b) (γ : ℝ) (r : ℕ) :
    minimumPaths b.inserted b.edgeTA γ b.off r =
      minimumPaths b.inserted (edgeDistance I) γ b.off r := by
  apply minimumPaths_congr_D
  intro P hP
  rw [mem_augmentingPaths] at hP
  apply netCost_congr
  intro e he
  have := pathEdges_mem_vert he
  exact edgeTA_eq hb (augmenting_mem hP _ this.1) (augmenting_mem hP _ this.2)

theorem cacheValid_congr {X : Type*} [MetricSpace X] {I : Input X} {γ : ℝ} {b1 b2 : View}
    (h1 : DataAgree I b1) (h2 : DataAgree I b2) (hi : b1.inserted = b2.inserted)
    (ho : b1.off = b2.off) (hc : b1.cache = b2.cache) (hv : CacheValid γ b1) :
    CacheValid γ b2 := by
  intro r hr
  have hr1 : r ∈ b1.freeRequests := by
    rw [mem_freeRequests] at hr ⊢; rw [hi, ho]; exact hr
  obtain ⟨hA, hB⟩ := hv r hr1
  rw [← hi, ← ho, ← hc]
  refine ⟨hA, fun P hP => ?_⟩
  have := hB P hP
  rw [minimumPaths_edgeTA h1] at this
  rw [hi, ho] at this ⊢
  rw [minimumPaths_edgeTA h2]; exact this

theorem selectPath_none (γ : ℝ) (tie : TieRule) (h : List View) (b : View) (r : ℕ) :
    selectPath γ tie h b r = none ↔ augmentingPaths b.inserted b.off r = ∅ := by
  unfold selectPath
  rw [← Finset.not_nonempty_iff_eq_empty, ← minimumPaths_nonempty_iff _ b.edgeTA γ]
  dsimp only
  split_ifs with hn <;> simp [hn]

theorem selectPath_some (γ : ℝ) (tie : TieRule) (h : List View) (b : View) (r : ℕ)
    (P : List Vertex) (hP : selectPath γ tie h b r = some P) :
    P ∈ minimumPaths b.inserted b.edgeTA γ b.off r := by
  unfold selectPath at hP
  dsimp only at hP
  split_ifs at hP with hn
  cases hP
  exact (tie.path h b r _ hn).2

theorem cacheValid_recache (γ : ℝ) (tie : TieRule) (h : List View) (b : View) :
    CacheValid γ (recache γ tie h b) := by
  intro r hr
  have hfr : (recache γ tie h b).freeRequests = b.freeRequests := rfl
  rw [hfr] at hr
  have hc : (recache γ tie h b).cache r = selectPath γ tie h b r := by
    simp [recache, hr]
  rw [hc]
  exact ⟨selectPath_none γ tie h b r, selectPath_some γ tie h b r⟩

/-! ## reveal and prepared -/

theorem inv_reveal {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) (c : ℝ)
    (hc : b.clock ≤ c) (hb : Inv I γ b) :
    Inv I γ (reveal I { b with clock := c }) ∧ Rev I (reveal I { b with clock := c }) := by
  obtain ⟨hS, hC, hD⟩ := hb
  set q := reveal I { b with clock := c } with hq
  have hvis : q.visible = I.arrived c := rfl
  have hins : q.inserted = b.inserted := rfl
  have hoff : q.off = b.off := rfl
  have hout : q.output = b.output := rfl
  have hcl : q.clock = c := rfl
  have hcache : q.cache = b.cache := rfl
  have harr : ∀ v, q.arrival v = if v ∈ I.arrived c then I.arrival v else 0 := fun v => rfl
  have hdist : ∀ u v, q.distance u v =
      if u ∈ I.arrived c ∧ v ∈ I.arrived c then dist (I.location u) (I.location v) else 0 :=
    fun u v => rfl
  have hinsArr : ∀ v ∈ b.inserted, v ∈ I.arrived c := by
    intro v hv
    rw [mem_arrived]
    exact ⟨hS.2.1 (hS.1 hv), (hD.1 v hv).1.trans hc⟩
  have hD' : DataAgree I q := by
    refine ⟨fun v hv => ?_, fun u hu v hv => ?_⟩
    · rw [hins] at hv
      refine ⟨by rw [hcl]; exact (hD.1 v hv).1.trans hc, ?_⟩
      rw [harr, if_pos (hinsArr v hv)]
    · rw [hins] at hu hv
      rw [hdist, if_pos ⟨hinsArr u hu, hinsArr v hv⟩]
  refine ⟨⟨?_, cacheValid_congr hD hD' hins.symm hoff.symm hcache.symm hC, hD'⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hS
    refine ⟨?_, ?_, h3, h4, h5, h6, h7, h8, h9⟩
    · intro v hv; rw [hvis]; exact hinsArr v hv
    · intro v hv; rw [hvis, mem_arrived] at hv; exact hv.1
  · refine ⟨fun v hv => ?_, fun u hu v hv => ?_⟩
    · rw [hvis] at hv
      have := (mem_arrived I c v).1 hv
      exact ⟨this.1, by rw [hcl]; exact this.2, by rw [harr, if_pos hv]⟩
    · rw [hvis] at hu hv
      rw [hdist, if_pos ⟨hu, hv⟩]

theorem prepared_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) :
    ∃ c, b.clock ≤ c ∧ prepared I γ b = reveal I { b with clock := c } := by
  unfold prepared
  dsimp only
  split_ifs with hn
  · exact ⟨b.clock, le_rfl, rfl⟩
  · split
    · exact ⟨b.clock, le_rfl, rfl⟩
    · rename_i t _
      exact ⟨max b.clock t, le_max_left _ _, rfl⟩

theorem mem_choices (γ : ℝ) (b : View) (e : EventChoice) :
    e ∈ choices γ b ↔ (∃ v, (v ∈ b.visible ∧ v ∉ b.inserted) ∧ e = .arrival v) ∨
      (∃ r, (r ∈ b.freeRequests ∧ b.ready γ r) ∧ e = .augmentation r) := by
  unfold choices
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩

end ENG
end BipartiteVRM.Competitive

namespace BipartiteVRM.Competitive
namespace ENG

theorem stateValid_insert {X : Type*} [MetricSpace X] {I : Input X} {p q : View} {v : Vertex}
    (hp : StateValid I p) (hv : v ∈ p.visible) (hi : q.inserted = insert v p.inserted)
    (hvis : q.visible = p.visible) (hoff : q.off = p.off) (hout : q.output = p.output) :
    StateValid I q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hi, hvis, hoff, hout]
  · exact Finset.insert_subset hv h1
  · exact h2
  · exact h3
  · intro e he
    exact ⟨Finset.mem_insert_of_mem (h4 e he).1, Finset.mem_insert_of_mem (h4 e he).2⟩
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

theorem dataAgree_insert {X : Type*} [MetricSpace X] {I : Input X} {p q : View} {v : Vertex}
    (hp : DataAgree I p) (hrev : Rev I p) (hv : v ∈ p.visible)
    (hi : q.inserted = insert v p.inserted) (hcl : q.clock = p.clock)
    (harr : q.arrival = p.arrival) (hdist : q.distance = p.distance)
    (hsub : p.inserted ⊆ p.visible) :
    DataAgree I q := by
  rw [DataAgree, hi, hcl, harr, hdist]
  refine ⟨fun w hw => ?_, fun u hu w hw => ?_⟩
  · have hw' : w ∈ p.visible := by
      rcases Finset.mem_insert.1 hw with rfl | h
      · exact hv
      · exact hsub h
    exact ⟨(hrev.1 w hw').2.1, (hrev.1 w hw').2.2⟩
  · have hu' : u ∈ p.visible := by
      rcases Finset.mem_insert.1 hu with rfl | h
      · exact hv
      · exact hsub h
    have hw' : w ∈ p.visible := by
      rcases Finset.mem_insert.1 hw with rfl | h
      · exact hv
      · exact hsub h
    exact hrev.2 u hu' w hw'

theorem mem_eventEdges (E : List MatchEvent) (e : Edge) :
    e ∈ eventEdges E ↔ ∃ ev ∈ E, (ev.request, ev.server) = e := by
  simp [eventEdges]

theorem mem_eventEdges_append (E : List MatchEvent) (ev : MatchEvent) (e : Edge) :
    e ∈ eventEdges (E ++ [ev]) ↔ e ∈ eventEdges E ∨ e = (ev.request, ev.server) := by
  simp [eventEdges, eq_comm]
  exact or_comm

theorem saturated_eventEdges_append (E : List MatchEvent) (ev : MatchEvent) (v : Vertex) :
    saturated (eventEdges (E ++ [ev])) v ↔
      saturated (eventEdges E) v ∨ v = .inl ev.request ∨ v = .inr ev.server := by
  cases v with
  | inl x =>
    simp only [saturated_inl, mem_eventEdges_append, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨e, he | rfl, rfl⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨e, he, rfl⟩ | rfl)
      · exact ⟨e, Or.inl he, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
  | inr y =>
    simp only [saturated_inr, mem_eventEdges_append, Sum.inr.injEq, reduceCtorEq, false_or]
    constructor
    · rintro ⟨e, he | rfl, rfl⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨e, he, rfl⟩ | rfl)
      · exact ⟨e, Or.inl he, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩

/-- The augmentation event preserves state validity. -/
theorem stateValid_aug {X : Type*} [MetricSpace X] {I : Input X} {p q : View} {r s : ℕ}
    {P : List Vertex} (hp : StateValid I p) (hD : DataAgree I p)
    (hP : Augmenting p.inserted p.off r P) (hs : P.getLast? = some (.inr s))
    (hi : q.inserted = p.inserted) (hvis : q.visible = p.visible)
    (hoff : q.off = augment p.off P)
    (hout : q.output = p.output ++ [⟨r, s, p.clock⟩]) :
    StateValid I q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  have hAR : ∀ x, (Sum.inl x : Vertex) ∈ p.inserted → x ∈ I.requests := fun x hx =>
    (inl_mem_items I x).1 (h2 (h1 hx))
  have hAS : ∀ y, (Sum.inr y : Vertex) ∈ p.inserted → y ∈ I.servers := fun y hy =>
    (inr_mem_items I y).1 (h2 (h1 hy))
  have hrin : (Sum.inl r : Vertex) ∈ p.inserted := augmenting_mem hP _ (aug_head_mem hP)
  have hsin : (Sum.inr s : Vertex) ∈ p.inserted := augmenting_mem hP _ (aug_last_mem hs)
  have hrfree : ¬ saturated (eventEdges p.output) (.inl r) := by
    rw [← h8]; exact hP.2.2.1
  have hsfree : ¬ saturated (eventEdges p.output) (.inr s) := by
    rw [← h8]
    obtain ⟨s', hs', hf⟩ := hP.2.2.2.1
    rw [hs] at hs'; cases hs'; exact hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hi, hvis, hoff, hout]
  · exact h1
  · exact h2
  · exact augment_isMatching h3 hP hAR hAS
  · exact augment_endpoints hP h4
  · obtain ⟨k1, k2, k3⟩ := h5
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases (mem_eventEdges_append _ _ _).1 he with he | rfl
      · exact k1 e he
      · exact ⟨trivial, hAR r hrin, hAS s hsin⟩
    · intro e he e' he' heq
      rcases (mem_eventEdges_append _ _ _).1 he with he | rfl <;>
        rcases (mem_eventEdges_append _ _ _).1 he' with he' | rfl
      · exact k2 e he e' he' heq
      · exact absurd ((saturated_inl _ _).2 ⟨e, he, heq⟩) hrfree
      · exact absurd ((saturated_inl _ _).2 ⟨e', he', heq.symm⟩) hrfree
      · rfl
    · intro e he e' he' heq
      rcases (mem_eventEdges_append _ _ _).1 he with he | rfl <;>
        rcases (mem_eventEdges_append _ _ _).1 he' with he' | rfl
      · exact k3 e he e' he' heq
      · exact absurd ((saturated_inr _ _).2 ⟨e, he, heq⟩) hsfree
      · exact absurd ((saturated_inr _ _).2 ⟨e', he', heq.symm⟩) hsfree
      · rfl
  · rw [List.map_append, List.nodup_append]
    refine ⟨h6, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst hab
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 ha
    exact hrfree ((saturated_inl _ _).2 ⟨_, (mem_eventEdges _ _).2 ⟨ev, hev, rfl⟩, rfl⟩)
  · rw [List.map_append, List.nodup_append]
    refine ⟨h7, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst hab
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 ha
    exact hsfree ((saturated_inr _ _).2 ⟨_, (mem_eventEdges _ _).2 ⟨ev, hev, rfl⟩, rfl⟩)
  · intro v
    rw [saturated_augment hP hs, saturated_eventEdges_append, h8]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact h9 e he
    · simp only [List.mem_singleton] at he
      subst he
      exact max_le (hD.1 _ hrin).1 (hD.1 _ hsin).1

theorem inv_applyEvent {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h : List View) (p : View) (hp : Inv I γ p) (hrev : Rev I p) (e : EventChoice)
    (he : e ∈ choices γ p) :
    Inv I γ (applyEvent γ tie h p e) ∧ (applyEvent γ tie h p e).clock = p.clock ∧
      p.output <+: (applyEvent γ tie h p e).output := by
  obtain ⟨hS, hC, hD⟩ := hp
  rcases (mem_choices γ p e).1 he with ⟨v, ⟨hvv, hvi⟩, rfl⟩ | ⟨r, ⟨hr, -⟩, rfl⟩
  · cases v with
    | inl r =>
      set b' : View := { p with inserted := insert (Sum.inl r) p.inserted } with hb'
      have hq : applyEvent γ tie h p (.arrival (.inl r)) =
          { b' with cache := Function.update p.cache r (selectPath γ tie h b' r) } := rfl
      rw [hq]
      set q : View := { b' with cache := Function.update p.cache r (selectPath γ tie h b' r) }
        with hqdef
      have hS' : StateValid I q := stateValid_insert hS hvv rfl rfl rfl rfl
      have hD' : DataAgree I q := dataAgree_insert hD hrev hvv rfl rfl rfl rfl hS.1
      refine ⟨⟨hS', ?_, hD'⟩, rfl, List.prefix_refl _⟩
      -- cache validity
      have hrfree : ¬ saturated p.off (.inl r) := by
        intro hsat
        obtain ⟨e', he', hee⟩ := (saturated_inl _ _).1 hsat
        have := (hS.2.2.2.1 e' he').1
        rw [hee] at this
        exact hvi this
      intro r' hr'
      rw [mem_freeRequests] at hr'
      by_cases hrr : r' = r
      · subst hrr
        have hc : q.cache r' = selectPath γ tie h b' r' := by simp [hqdef]
        rw [hc]
        exact ⟨selectPath_none γ tie h b' r', selectPath_some γ tie h b' r'⟩
      · have hc : q.cache r' = p.cache r' := by simp [hqdef, hrr]
        have hr1 : r' ∈ p.freeRequests := by
          rw [mem_freeRequests]
          refine ⟨?_, hr'.2⟩
          rcases Finset.mem_insert.1 hr'.1 with h' | h'
          · cases h'; exact absurd rfl hrr
          · exact h'
        have haug : augmentingPaths q.inserted q.off r' = augmentingPaths p.inserted p.off r' :=
          augmentingPaths_insert hrfree hrr
        rw [hc, haug]
        refine ⟨(hC r' hr1).1, fun P hP => ?_⟩
        rw [minimumPaths_eq_of_aug _ _ _ _ haug]
        exact (hC r' hr1).2 P hP
    | inr s =>
      have hq : applyEvent γ tie h p (.arrival (.inr s)) =
          recache γ tie h { p with inserted := insert (Sum.inr s) p.inserted } := rfl
      rw [hq]
      refine ⟨⟨stateValid_insert hS hvv rfl rfl rfl rfl, cacheValid_recache _ _ _ _,
        dataAgree_insert hD hrev hvv rfl rfl rfl rfl hS.1⟩, rfl, List.prefix_refl _⟩
  · -- augmentation
    simp only [applyEvent]
    split
    · exact ⟨⟨hS, hC, hD⟩, rfl, List.prefix_refl _⟩
    · rename_i P hcP
      split
      · exact ⟨⟨hS, hC, hD⟩, rfl, List.prefix_refl _⟩
      · rename_i s hts
        have hPmin := (hC r hr).2 P hcP
        have hP : Augmenting p.inserted p.off r P :=
          (mem_augmentingPaths _ _ _ _).1 (minimumPaths_subset _ _ _ _ _ hPmin)
        have hs : P.getLast? = some (.inr s) := by
          obtain ⟨s', hs', -⟩ := hP.2.2.2.1
          rw [terminal, hs'] at hts
          simp at hts
          rw [hs', hts]
        refine ⟨⟨stateValid_aug hS hD hP hs rfl rfl rfl rfl, cacheValid_recache _ _ _ _, ?_⟩,
          rfl, List.prefix_append _ _⟩
        exact hD

theorem inv_step {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h : List View) (b : View) (hb : Inv I γ b) :
    Inv I γ (step I γ tie h b) ∧ b.clock ≤ (step I γ tie h b).clock ∧
      b.output <+: (step I γ tie h b).output := by
  obtain ⟨c, hc, hp⟩ := prepared_eq I γ b
  obtain ⟨hinv, hrev⟩ := inv_reveal I γ b c hc hb
  unfold step
  dsimp only
  rw [hp]
  split_ifs with hn
  · obtain ⟨h1, h2, h3⟩ := inv_applyEvent I γ tie h _ hinv hrev _ (tie.event h _ _ hn).2
    exact ⟨h1, by rw [h2]; exact hc, h3⟩
  · exact ⟨hinv, hc, List.prefix_refl _⟩

theorem state_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    state I γ tie (n + 1) = if halted I γ (state I γ tie n) then state I γ tie n
      else step I γ tie (history I γ tie n) (state I γ tie n) := by
  unfold state
  rw [history]
  split_ifs
  · rfl
  · rw [List.getLastD_concat]

theorem inv_initial {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) :
    Inv I γ initialView := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [initialView], by simp [initialView], ?_, by simp [initialView], ?_,
      by simp [initialView], by simp [initialView], ?_, by simp [initialView]⟩
    · simp [initialView, IsMatching, TwoStageMatch.IsMatching]
    · simp [initialView, IsMatching, TwoStageMatch.IsMatching, eventEdges]
    · intro v; cases v <;> simp [initialView, saturated, eventEdges]
  · intro r hr
    rw [mem_freeRequests] at hr
    simp [initialView] at hr
  · refine ⟨by simp [initialView], by simp [initialView]⟩

theorem inv_state {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    Inv I γ (state I γ tie n) ∧ (state I γ tie n).clock ≤ (state I γ tie (n + 1)).clock ∧
      (state I γ tie n).output <+: (state I γ tie (n + 1)).output := by
  have hinv : ∀ n, Inv I γ (state I γ tie n) := by
    intro n
    induction n with
    | zero => exact inv_initial I γ
    | succ n ih =>
      rw [state_succ]
      split_ifs
      · exact ih
      · exact (inv_step I γ tie _ _ ih).1
  refine ⟨hinv n, ?_⟩
  rw [state_succ]
  split_ifs
  · exact ⟨le_rfl, List.prefix_refl _⟩
  · exact (inv_step I γ tie _ _ (hinv n)).2

end ENG
end BipartiteVRM.Competitive

open BipartiteVRM.Competitive

theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    StateValid I (state I γ tie n) ∧ CacheValid γ (state I γ tie n) ∧
    (∀ v ∈ (state I γ tie n).inserted, I.arrival v ≤ (state I γ tie n).clock ∧
        (state I γ tie n).arrival v = I.arrival v) ∧
    (∀ u ∈ (state I γ tie n).inserted, ∀ v ∈ (state I γ tie n).inserted,
        (state I γ tie n).distance u v = dist (I.location u) (I.location v)) ∧
    (state I γ tie n).clock ≤ (state I γ tie (n + 1)).clock ∧
    (state I γ tie n).output <+: (state I γ tie (n + 1)).output := by
  obtain ⟨⟨hS, hC, hD1, hD2⟩, hcl, hpre⟩ := ENG.inv_state I γ tie n
  exact ⟨hS, hC, hD1, hD2, hcl, hpre⟩
