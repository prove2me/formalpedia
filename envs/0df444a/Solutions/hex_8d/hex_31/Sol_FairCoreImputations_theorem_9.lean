-- Prove2me | solution 1 for FairCoreImputations.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:55:50.040857+00:00
-- url     : https://prove2.me/submissions/3b911c9c-e8bb-44a3-8754-adb3b907a170

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

open Finset AssignmentGame.CoreLP FairCoreImputations

namespace FCI9

variable {U V : Type*} [Fintype U] [Fintype V]

/-! ### graph lemmas -/

lemma adj_graphOf {T : Finset (U × V)} {x y : U ⊕ V} (h : (graphOf T).Adj x y) :
    ∃ e ∈ T, (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1) := by
  simp only [graphOf, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h2, h1⟩⟩

lemma adj_of_mem {T : Finset (U × V)} {e : U × V} (he : e ∈ T) :
    (graphOf T).Adj (Sum.inl e.1) (Sum.inr e.2) := by
  simp only [graphOf, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨e, he, rfl, rfl⟩⟩

lemma reach_of_mem {T : Finset (U × V)} {e : U × V} (he : e ∈ T) :
    (graphOf T).Reachable (Sum.inl e.1) (Sum.inr e.2) := (adj_of_mem he).reachable

/-- a set closed under the edges of `T` is closed under reachability -/
lemma closed_reach {T : Finset (U × V)} (S : Set (U ⊕ V))
    (hS : ∀ e ∈ T, (Sum.inl e.1 ∈ S ↔ Sum.inr e.2 ∈ S)) {x y : U ⊕ V}
    (h : (graphOf T).Reachable x y) : (x ∈ S ↔ y ∈ S) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    refine Iff.trans ?_ ih
    obtain ⟨e, he, h⟩ := adj_graphOf hadj
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS e he
    · exact (hS e he).symm

lemma reach_mono {T T2 : Finset (U × V)} (hT : T ⊆ T2) {x y : U ⊕ V}
    (h : (graphOf T).Reachable x y) : (graphOf T2).Reachable x y := by
  refine h.mono ?_
  intro a b hab
  simp only [graphOf, SimpleGraph.fromRel_adj] at hab ⊢
  refine ⟨hab.1, ?_⟩
  rcases hab.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact Or.inl ⟨e, hT he, h1, h2⟩
  · exact Or.inr ⟨e, hT he, h1, h2⟩

/-- reachability inside a closed set only uses the edges touching it -/
lemma reach_restrict {T T2 : Finset (U × V)} (S : Set (U ⊕ V))
    (hS : ∀ e ∈ T, (Sum.inl e.1 ∈ S ↔ Sum.inr e.2 ∈ S))
    (hT : ∀ e ∈ T, Sum.inl e.1 ∈ S → e ∈ T2) {x y : U ⊕ V} (hx : x ∈ S)
    (h : (graphOf T).Reachable x y) : (graphOf T2).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj q ih =>
    obtain ⟨e, he, h⟩ := adj_graphOf hadj
    have he2 : e ∈ T2 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT e he hx
      · exact hT e he ((hS e he).2 hx)
    have hb : b ∈ S := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hS e he).1 hx
      · exact (hS e he).2 hx
    have hab : (graphOf T2).Reachable a b := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reach_of_mem he2
      · exact (reach_of_mem he2).symm
    exact hab.trans (ih hb)

/-- the component of `z` after adding the edge `e` from `z` to `z'` -/
lemma reach_insert [DecidableEq (U × V)] {T : Finset (U × V)} {e : U × V} {z z' : U ⊕ V}
    (hz : (z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1))
    {y : U ⊕ V} (h : (graphOf (insert e T)).Reachable z y) :
    (graphOf T).Reachable z y ∨ (graphOf T).Reachable z' y := by
  let S : Set (U ⊕ V) := {w | (graphOf T).Reachable z w ∨ (graphOf T).Reachable z' w}
  have hS : ∀ f ∈ insert e T, (Sum.inl f.1 ∈ S ↔ Sum.inr f.2 ∈ S) := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => Or.inr (SimpleGraph.Reachable.refl _),
          fun _ => Or.inl (SimpleGraph.Reachable.refl _)⟩
      · exact ⟨fun _ => Or.inl (SimpleGraph.Reachable.refl _),
          fun _ => Or.inr (SimpleGraph.Reachable.refl _)⟩
    · have r := reach_of_mem hf
      constructor
      · rintro (h | h)
        · exact Or.inl (h.trans r)
        · exact Or.inr (h.trans r)
      · rintro (h | h)
        · exact Or.inl (h.trans r.symm)
        · exact Or.inr (h.trans r.symm)
  exact (closed_reach S hS h).1 (Or.inl (SimpleGraph.Reachable.refl _))

/-! ### minSubtree -/

lemma minSubtree_req (a : U → V → ℝ) (T : Finset (U × V)) (R req : Set (U ⊕ V)) :
    req ⊆ minSubtree a T R req := by
  unfold minSubtree
  exact Set.subset_sInter (fun X hX => hX.1)

lemma minSubtree_cases (a : U → V → ℝ) (T : Finset (U × V)) (R req : Set (U ⊕ V)) :
    minSubtree a T R req = Set.univ ∨
      (minSubtree a T R req ⊆ R ∧ ∀ x ∈ minSubtree a T R req, h0Component a x ⊆ minSubtree a T R req) := by
  unfold minSubtree
  by_cases hne : {X | req ⊆ X ∧ X ⊆ R ∧ (∀ x ∈ X, h0Component a x ⊆ X) ∧
      ((graphOf T).induce X).Connected} = ∅
  · left; rw [hne, Set.sInter_empty]
  · right
    obtain ⟨X0, hX0⟩ := Set.nonempty_iff_ne_empty.2 hne
    refine ⟨(Set.sInter_subset_of_mem hX0).trans hX0.2.1, ?_⟩
    intro x hx
    apply Set.subset_sInter
    intro X hX
    exact hX.2.2.1 x (hx X hX)

end FCI9

open Finset AssignmentGame.CoreLP FairCoreImputations

namespace FCI9

variable {U V : Type*} [Fintype U] [Fintype V]

/-! ### basic state lemmas -/

lemma setStatus_in {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∈ X) :
    (setStatus s X st).status y = st := by
  simp [setStatus, h]

lemma setStatus_out {s : AlgState U V} {X : Set (U ⊕ V)} {st : Status} {y : U ⊕ V} (h : y ∉ X) :
    (setStatus s X st).status y = s.status y := by
  simp [setStatus, h]

@[simp] lemma setStatus_T (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).T = s.T := rfl
@[simp] lemma setStatus_root (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).root = s.root := rfl
@[simp] lemma setStatus_pay (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).pay = s.pay := rfl
@[simp] lemma setStatus_clock (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) :
    (setStatus s X st).clock = s.clock := rfl

@[simp] lemma cleanup_status (a : U → V → ℝ) (s : AlgState U V) :
    (cleanup a s).status = s.status := rfl
@[simp] lemma cleanup_pay (a : U → V → ℝ) (s : AlgState U V) : (cleanup a s).pay = s.pay := rfl
@[simp] lemma cleanup_clock (a : U → V → ℝ) (s : AlgState U V) :
    (cleanup a s).clock = s.clock := rfl

lemma mem_cleanup_T (a : U → V → ℝ) (s : AlgState U V) (e : U × V) :
    e ∈ (cleanup a s).T ↔ e ∈ s.T ∧ (e ∈ tightCore a ∨
      (s.status (Sum.inl e.1) ≠ .bin ∧ s.status (Sum.inr e.2) ≠ .bin)) := by
  simp [cleanup]

lemma mem_cleanup_root (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    x ∈ (cleanup a s).root ↔ x ∈ s.root ∧ s.status x = .active := by
  simp [cleanup]

/-! ### invariants -/

/-- every edge of `T` joins two vertices of the same status -/
def EdgesHomog (s : AlgState U V) : Prop :=
  ∀ e ∈ s.T, s.status (Sum.inl e.1) = s.status (Sum.inr e.2)

/-- the structural invariant -/
def Inv (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  EdgesHomog s ∧ tightCore a ⊆ s.T ∧
    ∀ x, s.status x = .active → ∃ r ∈ s.root, (graphOf s.T).Reachable x r

lemma homog_reach {s : AlgState U V} (h : EdgesHomog s) {x y : U ⊕ V}
    (hr : (graphOf s.T).Reachable x y) : s.status x = s.status y := by
  have := closed_reach {w | s.status w = s.status x} (fun e he => by
    simp only [Set.mem_setOf_eq]; rw [h e he]) hr
  exact (this.1 rfl).symm

lemma comp_closed (T : Finset (U × V)) (x : U ⊕ V) :
    ∀ e ∈ T, (Sum.inl e.1 ∈ compOf T x ↔ Sum.inr e.2 ∈ compOf T x) := by
  intro e he
  have r := reach_of_mem he
  simp only [compOf, Set.mem_setOf_eq]
  exact ⟨fun h => h.trans r, fun h => h.trans r.symm⟩

lemma mem_comp_self (T : Finset (U × V)) (x : U ⊕ V) : x ∈ compOf T x :=
  SimpleGraph.Reachable.refl _

lemma h0_closed_tight (a : U → V → ℝ) (X : Set (U ⊕ V))
    (hX : ∀ x ∈ X, h0Component a x ⊆ X) : ∀ e ∈ tightCore a, (Sum.inl e.1 ∈ X ↔ Sum.inr e.2 ∈ X) := by
  intro e he
  have r := reach_of_mem he
  constructor
  · intro h; exact hX _ h r
  · intro h; exact hX _ h r.symm

/-- the initial state satisfies the invariant -/
lemma inv_initial {d : Dir} {a : U → V → ℝ} {s : AlgState U V} (h : IsInitial d a s) : Inv a s := by
  obtain ⟨-, -, hT, -, hst⟩ := h
  have key : ∀ x, s.status x = .bin ∨ s.status x = .frozen := by
    intro x
    by_cases hf : IsFundamentalComponent a (h0Component a x)
    · exact Or.inl ((hst x).1 hf)
    · exact Or.inr ((hst x).2 hf)
  refine ⟨?_, hT ▸ subset_refl _, ?_⟩
  · intro e he
    rw [hT] at he
    have r := reach_of_mem he
    have heq : h0Component a (Sum.inl e.1) = h0Component a (Sum.inr e.2) := by
      ext y
      simp only [h0Component, compOf, Set.mem_setOf_eq]
      exact ⟨fun h => r.symm.trans h, fun h => r.trans h⟩
    by_cases hf : IsFundamentalComponent a (h0Component a (Sum.inl e.1))
    · rw [(hst _).1 hf, (hst _).1 (heq ▸ hf)]
    · rw [(hst _).2 hf, (hst _).2 (heq ▸ hf)]
  · intro x hx
    rcases key x with h | h <;> rw [h] at hx <;> cases hx

/-! ### preservation: activation -/

lemma activate_status_in {s : AlgState U V} {x y : U ⊕ V} (hy : y ∈ s.comp x) :
    (activateComp s x).status y = .active := setStatus_in hy
lemma activate_status_out {s : AlgState U V} {x y : U ⊕ V} (hy : y ∉ s.comp x) :
    (activateComp s x).status y = s.status y := setStatus_out hy
@[simp] lemma activate_T (s : AlgState U V) (x : U ⊕ V) : (activateComp s x).T = s.T := rfl
@[simp] lemma activate_root (s : AlgState U V) (x : U ⊕ V) :
    (activateComp s x).root = s.root ∪ s.comp x := rfl

lemma inv_activate {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (x : U ⊕ V) :
    Inv a (activateComp s x) := by
  obtain ⟨hH, hT, hR⟩ := hI
  refine ⟨?_, hT, ?_⟩
  · intro e he
    simp only [activate_T] at he
    have hc := comp_closed s.T x e he
    by_cases h1 : Sum.inl e.1 ∈ s.comp x
    · rw [activate_status_in h1, activate_status_in (hc.1 h1)]
    · have h2 : Sum.inr e.2 ∉ s.comp x := fun h => h1 (hc.2 h)
      rw [activate_status_out h1, activate_status_out h2]; exact hH e he
  · intro y hy
    simp only [activate_T, activate_root]
    by_cases h1 : y ∈ s.comp x
    · exact ⟨x, Or.inr (mem_comp_self _ _), (h1 : (graphOf s.T).Reachable x y).symm⟩
    · rw [activate_status_out h1] at hy
      obtain ⟨r, hr, hreach⟩ := hR y hy
      exact ⟨r, Or.inl hr, hreach⟩

/-! ### preservation: settling a closed set -/

/-- A general "settle" step: inside a set `D` closed under `T' ⊇ T`, the part `X` gets the
settled status `st` and `D \ X` goes to `Bin`, then cleanup. -/
lemma inv_settle {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (s1 : AlgState U V)
    (h1s : s1.status = s.status) (h1r : s1.root = s.root) (hT1 : s.T ⊆ s1.T)
    (D X : Set (U ⊕ V)) (st : Status) (hst : st ≠ .bin) (hst2 : st ≠ .active)
    (hD : ∀ e ∈ s1.T, (Sum.inl e.1 ∈ D ↔ Sum.inr e.2 ∈ D))
    (hnew : ∀ e ∈ s1.T, e ∉ s.T → Sum.inl e.1 ∈ D)
    (hX : X = Set.univ ∨ (X ⊆ D ∧ ∀ x ∈ X, h0Component a x ⊆ X)) :
    Inv a (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)) := by
  classical
  obtain ⟨hH, hT, hR⟩ := hI
  set s2 := setStatus (setStatus s1 (D \ X) .bin) X st with hs2
  have st2 : ∀ y, s2.status y = if y ∈ X then st else if y ∈ D then .bin else s.status y := by
    intro y
    by_cases hyX : y ∈ X
    · rw [if_pos hyX, hs2, setStatus_in hyX]
    · rw [if_neg hyX, hs2, setStatus_out hyX]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD, setStatus_in (show y ∈ D \ X from ⟨hyD, hyX⟩)]
      · rw [if_neg hyD, setStatus_out (show y ∉ D \ X from fun h => hyD h.1), h1s]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_cleanup_T] at he
    obtain ⟨he1, he2⟩ := he
    simp only [cleanup_status]
    rw [st2, st2]
    rcases hX with hX | ⟨hXD, hXc⟩
    · simp [hX]
    by_cases hin : Sum.inl e.1 ∈ D
    · have hin2 := (hD e he1).1 hin
      by_cases hx1 : Sum.inl e.1 ∈ X <;> by_cases hx2 : Sum.inr e.2 ∈ X
      · simp [hx1, hx2]
      · exfalso
        rcases he2 with ht | ⟨-, hb⟩
        · exact hx2 ((h0_closed_tight a X hXc e ht).1 hx1)
        · rw [st2] at hb; simp [hx2, hin2] at hb
      · exfalso
        rcases he2 with ht | ⟨hb, -⟩
        · exact hx1 ((h0_closed_tight a X hXc e ht).2 hx2)
        · rw [st2] at hb; simp [hx1, hin] at hb
      · simp [hx1, hx2, hin, hin2]
    · have hin2 : Sum.inr e.2 ∉ D := fun h => hin ((hD e he1).2 h)
      have hx1 : Sum.inl e.1 ∉ X := fun h => hin (hXD h)
      have hx2 : Sum.inr e.2 ∉ X := fun h => hin2 (hXD h)
      have heT : e ∈ s.T := by
        by_contra hn; exact hin (hnew e he1 hn)
      simp only [hx1, hx2, hin, hin2, if_false]
      exact hH e heT
  · intro e he
    rw [mem_cleanup_T]
    exact ⟨hT1 (hT he), Or.inl he⟩
  · intro y hy
    simp only [cleanup_status] at hy
    rw [st2] at hy
    have hyX : y ∉ X := by intro h; rw [if_pos h] at hy; exact hst2 hy
    rw [if_neg hyX] at hy
    have hyD : y ∉ D := by intro h; rw [if_pos h] at hy; cases hy
    rw [if_neg hyD] at hy
    obtain ⟨r, hr, hreach⟩ := hR y hy
    -- the old component of `y` avoids `D`
    let S : Set (U ⊕ V) := {w | (graphOf s.T).Reachable y w}
    have hSD : ∀ w ∈ S, w ∉ D := by
      intro w hw hwD
      have := closed_reach D hD (reach_mono hT1 (hw : (graphOf s.T).Reachable y w))
      exact hyD (this.2 hwD)
    have hSX : ∀ w ∈ S, w ∉ X := by
      intro w hw hwX
      rcases hX with hX | ⟨hXD, -⟩
      · rw [hX] at hyX; exact hyX trivial
      · exact hSD w hw (hXD hwX)
    have hSact : ∀ w ∈ S, s.status w = .active := by
      intro w hw; rw [← homog_reach hH hw, hy]
    have hS2 : ∀ w ∈ S, s2.status w = .active := by
      intro w hw; rw [st2, if_neg (hSX w hw), if_neg (hSD w hw), hSact w hw]
    refine ⟨r, ?_, ?_⟩
    · rw [mem_cleanup_root]
      exact ⟨by rw [setStatus_root, setStatus_root, h1r]; exact hr, hS2 r hreach⟩
    · apply reach_restrict S (comp_closed s.T y) _ (SimpleGraph.Reachable.refl _) hreach
      intro e he hS
      have hS' := (comp_closed s.T y e he).1 hS
      rw [mem_cleanup_T]
      refine ⟨hT1 he, Or.inr ⟨?_, ?_⟩⟩
      · rw [hS2 _ hS]; decide
      · rw [hS2 _ hS']; decide


/-- merging into an active component (Step 2(c)(iii)) -/
lemma inv_merge {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) (s1 : AlgState U V)
    (h1s : s1.status = s.status) (h1r : s1.root = s.root) (hT1 : s.T ⊆ s1.T) (z : U ⊕ V)
    (hz : s.status z = .active)
    (hnew : ∀ e ∈ s1.T, e ∉ s.T → Sum.inl e.1 ∈ compOf s1.T z) :
    Inv a (cleanup a (setStatus s1 (compOf s1.T z) .active)) := by
  classical
  obtain ⟨hH, hT, hR⟩ := hI
  set R := compOf s1.T z with hRdef
  set s2 := setStatus s1 R .active with hs2
  have hD := comp_closed s1.T z
  have st2 : ∀ y, s2.status y = if y ∈ R then .active else s.status y := by
    intro y
    by_cases hy : y ∈ R
    · rw [if_pos hy, hs2, setStatus_in hy]
    · rw [if_neg hy, hs2, setStatus_out hy, h1s]
  -- a vertex outside `R` keeps its whole old component outside `R`
  have outside : ∀ y, y ∉ R → s.status y = .active →
      ∃ r ∈ (cleanup a s2).root, (graphOf (cleanup a s2).T).Reachable y r := by
    intro y hyR hy
    obtain ⟨r, hr, hreach⟩ := hR y hy
    let S : Set (U ⊕ V) := {w | (graphOf s.T).Reachable y w}
    have hSR : ∀ w ∈ S, w ∉ R := by
      intro w hw hwR
      have := closed_reach R hD (reach_mono hT1 (hw : (graphOf s.T).Reachable y w))
      exact hyR (this.2 hwR)
    have hS2 : ∀ w ∈ S, s2.status w = .active := by
      intro w hw; rw [st2, if_neg (hSR w hw), ← homog_reach hH hw, hy]
    refine ⟨r, ?_, ?_⟩
    · rw [mem_cleanup_root]
      exact ⟨by rw [setStatus_root, h1r]; exact hr, hS2 r hreach⟩
    · apply reach_restrict S (comp_closed s.T y) _ (SimpleGraph.Reachable.refl _) hreach
      intro e he hS
      have hS' := (comp_closed s.T y e he).1 hS
      rw [mem_cleanup_T]
      refine ⟨hT1 he, Or.inr ⟨?_, ?_⟩⟩
      · rw [hS2 _ hS]; decide
      · rw [hS2 _ hS']; decide
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_cleanup_T] at he
    obtain ⟨he1, -⟩ := he
    simp only [cleanup_status]
    rw [st2, st2]
    by_cases hin : Sum.inl e.1 ∈ R
    · rw [if_pos hin, if_pos ((hD e he1).1 hin)]
    · have hin2 : Sum.inr e.2 ∉ R := fun h => hin ((hD e he1).2 h)
      rw [if_neg hin, if_neg hin2]
      have heT : e ∈ s.T := by by_contra hn; exact hin (hnew e he1 hn)
      exact hH e heT
  · intro e he
    rw [mem_cleanup_T]
    exact ⟨hT1 (hT he), Or.inl he⟩
  · intro y hy
    simp only [cleanup_status] at hy
    rw [st2] at hy
    by_cases hyR : y ∈ R
    · obtain ⟨r, hr, hreach⟩ := hR z hz
      have hrR : r ∈ R := (closed_reach R hD (reach_mono hT1 hreach)).1 (mem_comp_self _ _)
      refine ⟨r, ?_, ?_⟩
      · rw [mem_cleanup_root]
        refine ⟨by rw [setStatus_root, h1r]; exact hr, ?_⟩
        rw [st2, if_pos hrR]
      · have h1 : (graphOf s1.T).Reachable y r :=
          (hyR : (graphOf s1.T).Reachable z y).symm.trans (reach_mono hT1 hreach)
        apply reach_restrict R hD _ hyR h1
        intro e he hS
        have hS' := (hD e he).1 hS
        rw [mem_cleanup_T]
        refine ⟨he, Or.inr ⟨?_, ?_⟩⟩
        · rw [st2, if_pos hS]; decide
        · rw [st2, if_pos hS']; decide
    · rw [if_neg hyR] at hy
      exact outside y hyR hy


lemma endpoint_in_comp [DecidableEq (U × V)] {T : Finset (U × V)} {e : U × V} {z z' : U ⊕ V}
    (hor : (z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1)) :
    ∀ f ∈ insert e T, f ∉ T → Sum.inl f.1 ∈ compOf (insert e T) z := by
  intro f hf hfT
  have : f = e := by
    rcases Finset.mem_insert.1 hf with h | h
    · exact h
    · exact absurd h hfT
  subst this
  rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact mem_comp_self _ _
  · exact (reach_of_mem (Finset.mem_insert_self f T)).symm

lemma inv_step {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step d a stop s s') : Inv a s' := by
  cases h with
  | activate x _ _ => exact inv_activate hI x
  | repaired x _ _ =>
    unfold finishRepaired
    exact inv_settle hI s rfl rfl (subset_refl _) (s.comp x) _ .fullyRepaired (by decide) (by decide)
      (comp_closed s.T x) (fun e he hn => absurd he hn) (minSubtree_cases a _ _ _)
  | legitimate e z z' hl =>
    obtain ⟨hor, -, -, -, -, hz, -, -, -⟩ := hl
    classical
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    · apply inv_merge hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · exact hz
      · exact endpoint_in_comp hor
    all_goals
      apply inv_settle hI
      · rfl
      · rfl
      · exact Finset.subset_insert _ _
      · decide
      · decide
      · exact comp_closed _ z
      · exact endpoint_in_comp hor
      · exact minSubtree_cases a _ _ _
  | advance δ _ _ _ _ _ _ => exact hI

end FCI9

open Finset AssignmentGame.CoreLP FairCoreImputations

namespace FCI9

variable {U V : Type*} [Fintype U] [Fintype V]

/-- settled = Frozen or Fully-Repaired -/
def Settled (s : AlgState U V) (x : U ⊕ V) : Prop :=
  s.status x = .frozen ∨ s.status x = .fullyRepaired

noncomputable def numSettled (s : AlgState U V) : ℕ :=
  open Classical in (univ.filter (fun x => Settled s x)).card

noncomputable def numBin (s : AlgState U V) : ℕ :=
  open Classical in (univ.filter (fun x => s.status x = .bin)).card

lemma numSettled_le (s : AlgState U V) : numSettled s ≤ Fintype.card (U ⊕ V) := by
  classical
  unfold numSettled
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma numBin_le (s : AlgState U V) : numBin s ≤ Fintype.card (U ⊕ V) := by
  classical
  unfold numBin
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma numSettled_lt {s s' : AlgState U V} (hmono : ∀ x, Settled s x → Settled s' x)
    (hnew : ∃ w, ¬ Settled s w ∧ Settled s' w) : numSettled s < numSettled s' := by
  classical
  unfold numSettled
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨w, h1, h2⟩ := hnew
    exact ⟨w, by simpa using h2, by simpa using h1⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hmono x hx

lemma numSettled_eq {s s' : AlgState U V} (h : ∀ x, Settled s' x ↔ Settled s x) :
    numSettled s' = numSettled s := by
  classical
  unfold numSettled
  congr 1; ext x; simp [h x]

lemma numBin_lt {s s' : AlgState U V} (hmono : ∀ x, s'.status x = .bin → s.status x = .bin)
    (hnew : ∃ w, s.status w = .bin ∧ s'.status w ≠ .bin) : numBin s' < numBin s := by
  classical
  unfold numBin
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨w, h1, h2⟩ := hnew
    exact ⟨w, by simpa using h1, by simpa using h2⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hmono x hx

/-- the potential `Φ` -/
noncomputable def Phi (s : AlgState U V) : ℕ :=
  (Fintype.card (U ⊕ V) + 1) * (Fintype.card (U ⊕ V) - numSettled s) + numBin s

lemma Phi_lt_of_settle {s s' : AlgState U V} (h : numSettled s < numSettled s') : Phi s' < Phi s := by
  unfold Phi
  have h1 := numSettled_le s'
  have h2 := numBin_le s'
  set N := Fintype.card (U ⊕ V)
  obtain ⟨k, hk⟩ : ∃ k, N - numSettled s = (N - numSettled s') + 1 + k := ⟨numSettled s' - numSettled s - 1, by omega⟩
  rw [hk]
  nlinarith

lemma Phi_lt_of_bin {s s' : AlgState U V} (h1 : numSettled s' = numSettled s)
    (h2 : numBin s' < numBin s) : Phi s' < Phi s := by
  unfold Phi; rw [h1]; omega

/-- the settle step strictly increases the number of settled vertices -/
lemma settle_numSettled {a : U → V → ℝ} {s : AlgState U V} (s1 : AlgState U V)
    (h1s : s1.status = s.status) (D X : Set (U ⊕ V)) (st : Status)
    (hst : st = .frozen ∨ st = .fullyRepaired)
    (hDX : ∀ y ∈ D, y ∉ X → ¬ Settled s y) (hw : ∃ w ∈ X, ¬ Settled s w) :
    numSettled s < numSettled (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)) := by
  classical
  have st2 : ∀ y, (cleanup a (setStatus (setStatus s1 (D \ X) .bin) X st)).status y =
      if y ∈ X then st else if y ∈ D then .bin else s.status y := by
    intro y
    simp only [cleanup_status]
    by_cases hyX : y ∈ X
    · rw [if_pos hyX, setStatus_in hyX]
    · rw [if_neg hyX, setStatus_out hyX]
      by_cases hyD : y ∈ D
      · rw [if_pos hyD, setStatus_in (show y ∈ D \ X from ⟨hyD, hyX⟩)]
      · rw [if_neg hyD, setStatus_out (show y ∉ D \ X from fun h => hyD h.1), h1s]
  apply numSettled_lt
  · intro x hx
    unfold Settled; rw [st2]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX]; exact hst
    · rw [if_neg hxX]
      by_cases hxD : x ∈ D
      · exact absurd hx (hDX x hxD hxX)
      · rw [if_neg hxD]; exact hx
  · obtain ⟨w, hwX, hw⟩ := hw
    refine ⟨w, hw, ?_⟩
    unfold Settled; rw [st2, if_pos hwX]; exact hst


lemma settled_of_status {s : AlgState U V} {x : U ⊕ V} (h : s.status x = .active ∨ s.status x = .bin) :
    ¬ Settled s x := by
  unfold Settled
  rcases h with h | h <;> rw [h] <;> decide

lemma comp_status {a : U → V → ℝ} {s : AlgState U V} (hI : Inv a s) {x y : U ⊕ V}
    (hy : y ∈ s.comp x) : s.status y = s.status x :=
  (homog_reach hI.1 hy).symm

/-- every non-advance step decreases `Φ`; an advance keeps the status. -/
lemma step_measure {d : Dir} {a : U → V → ℝ} {stop : AlgState U V → Prop} {s s' : AlgState U V}
    (hI : Inv a s) (h : Step d a stop s s') :
    (s'.status = s.status ∧ ¬ AnyEvent d a s ∧ (AnyEvent d a s' ∨ stop s')) ∨ Phi s' < Phi s := by
  classical
  cases h with
  | activate x hx _ =>
    right
    apply Phi_lt_of_bin
    · apply numSettled_eq
      intro y
      by_cases hy : y ∈ s.comp x
      · rw [Settled, Settled, activate_status_in hy, comp_status hI hy, hx]
        simp
      · rw [Settled, Settled, activate_status_out hy]
    · apply numBin_lt
      · intro y hy
        by_cases hyc : y ∈ s.comp x
        · rw [activate_status_in hyc] at hy; cases hy
        · rwa [activate_status_out hyc] at hy
      · exact ⟨x, hx, by rw [activate_status_in (mem_comp_self _ _)]; decide⟩
  | repaired x hx _ =>
    right
    apply Phi_lt_of_settle
    unfold finishRepaired
    apply settle_numSettled s rfl _ _ _ (Or.inr rfl)
    · intro y hy _
      exact settled_of_status (Or.inl (by rw [comp_status hI hy, hx]))
    · obtain ⟨r, hr, hreach⟩ := hI.2.2 x hx
      refine ⟨r, ?_, settled_of_status (Or.inl ?_)⟩
      · unfold minSub1
        apply minSubtree_req
        exact Or.inl ⟨hreach, hr⟩
      · rw [comp_status hI (show r ∈ s.comp x from hreach), hx]
  | legitimate e z z' hl =>
    right
    obtain ⟨hor, -, -, -, -, hz, -, -, -⟩ := hl
    have hz'R : ∀ T : Finset (U × V), z' ∈ compOf (insert e T) z := by
      intro T
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reach_of_mem (Finset.mem_insert_self e T)
      · exact (reach_of_mem (Finset.mem_insert_self e T)).symm
    have hR : ∀ y, y ∈ compOf (insert e s.T) z → s.status y = s.status z ∨ s.status y = s.status z' := by
      intro y hy
      rcases reach_insert hor hy with h | h
      · exact Or.inl (comp_status hI h)
      · exact Or.inr (comp_status hI h)
    unfold processEdge
    dsimp only
    rcases hst : s.status z' with _ | _ | _ | _ <;> (try rw [hst]) <;> dsimp only
    · -- merge with a Bin component
      apply Phi_lt_of_bin
      · apply numSettled_eq
        intro y
        by_cases hy : y ∈ compOf (insert e s.T) z
        · rw [Settled, Settled, cleanup_status, setStatus_in hy]
          have : ¬ Settled s y := by
            apply settled_of_status
            rcases hR y hy with h | h
            · exact Or.inl (h.trans hz)
            · exact Or.inr (h.trans hst)
          unfold Settled at this
          simp only [this, iff_false]
          decide
        · rw [Settled, Settled, cleanup_status, setStatus_out hy]
      · apply numBin_lt
        · intro y hy
          rw [cleanup_status] at hy
          by_cases hyc : y ∈ compOf (insert e s.T) z
          · rw [setStatus_in hyc] at hy; cases hy
          · rwa [setStatus_out hyc] at hy
        · exact ⟨z', hst, by rw [cleanup_status, setStatus_in (hz'R s.T)]; decide⟩
    all_goals
      apply Phi_lt_of_settle
      refine settle_numSettled (a := a) _ ?_ _ _ _ ?_ ?_ ?_
      · rfl
      · first | exact Or.inl rfl | exact Or.inr rfl
      · intro y hy hyX
        rcases hR y hy with h | h
        · exact settled_of_status (Or.inl (h.trans hz))
        · first
          | exact settled_of_status (Or.inl (h.trans hst))
          | (exfalso; apply hyX; apply minSubtree_req
             rcases reach_insert hor hy with h' | h'
             · exfalso
               have := comp_status hI h'
               rw [this, hz] at h; rw [hst] at h; cases h
             · simp only [Set.mem_union]; left; left; exact h')
      · refine ⟨z, ?_, settled_of_status (Or.inl hz)⟩
        apply minSubtree_req
        simp only [Set.mem_union]
        first
        | (left; left; right; exact SimpleGraph.Reachable.refl _)
        | (right; exact SimpleGraph.Reachable.refl _)
  | advance δ _ hno _ _ _ hend =>
    left
    exact ⟨rfl, hno, hend⟩


/-- the strictly decreasing measure `Ψ` -/
noncomputable def Psi (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : ℕ :=
  open Classical in 2 * Phi s + (if AnyEvent d a s then 0 else 1)

lemma Phi_congr {s s' : AlgState U V} (h : s'.status = s.status) : Phi s' = Phi s := by
  unfold Phi numSettled numBin Settled; rw [h]

lemma Psi_lt {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hI : Inv a s)
    (h : Step d a (fun _ => False) s s') : Psi d a s' < Psi d a s := by
  classical
  rcases step_measure hI h with ⟨hst, hno, hend⟩ | hlt
  · have hev : AnyEvent d a s' := by simpa using hend
    unfold Psi
    rw [Phi_congr hst, if_pos hev, if_neg hno]
    omega
  · unfold Psi
    split_ifs <;> omega

lemma Psi_le (d : Dir) (a : U → V → ℝ) (s : AlgState U V) :
    Psi d a s ≤ 2 * ((Fintype.card (U ⊕ V) + 1) * Fintype.card (U ⊕ V) + Fintype.card (U ⊕ V)) + 1 := by
  classical
  unfold Psi Phi
  have h1 := numBin_le s
  have h2 : Fintype.card (U ⊕ V) - numSettled s ≤ Fintype.card (U ⊕ V) := Nat.sub_le _ _
  have h3 := Nat.mul_le_mul_left (Fintype.card (U ⊕ V) + 1) h2
  split_ifs <;> omega

/-- every run from an initial state has at most `Ψ(f 0)` steps -/
lemma run_length {d : Dir} {a : U → V → ℝ} (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial d a (f 0)) (hstep : ∀ t < k, Step d a (fun _ => False) (f t) (f (t + 1))) :
    k ≤ Psi d a (f 0) := by
  have key : ∀ t ≤ k, Inv a (f t) ∧ Psi d a (f t) + t ≤ Psi d a (f 0) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨inv_initial h0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hI, hP⟩ := ih (by omega)
      have hs := hstep t (by omega)
      exact ⟨inv_step hI hs, by have := Psi_lt hI hs; omega⟩
  have := (key k le_rfl).2
  omega

/-! ### the cost bound -/

lemma numEdges_pos {d : Dir} {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) {s : AlgState U V}
    (h0 : IsInitial d a s) : 1 ≤ numEdges a := by
  classical
  obtain ⟨-, ⟨⟨x, -, hx, -⟩, -⟩, -⟩ := h0
  by_contra hm
  have hE : edges a = ∅ := by
    unfold numEdges at hm
    exact Finset.card_eq_zero.1 (by omega)
  have hzero : ∀ i j, a i j = 0 := by
    intro i j
    have : (i, j) ∉ edges a := by rw [hE]; simp
    simp [edges] at this
    exact le_antisymm this (ha i j)
  have hw : worth a univ univ = 0 := by
    unfold worth
    have : (matchings (univ : Finset U) (univ : Finset V)).sup' ⟨∅, empty_mem_matchings _ _⟩
        (fun P => ∑ p ∈ P, a p.1 p.2) =
        (matchings (univ : Finset U) (univ : Finset V)).sup' ⟨∅, empty_mem_matchings _ _⟩
        (fun _ => (0 : ℝ)) := by
      apply Finset.sup'_congr _ rfl
      intro P _; simp [hzero]
    rw [this]; exact Finset.sup'_const _ _
  have hmax : IsMaxWeightMatching a ∅ := by
    refine ⟨?_, Finset.empty_subset _, ?_⟩
    · simp [IsMatching]
    · rw [hw]; simp [weight]
  obtain ⟨e, he, -⟩ := hx ∅ hmax
  simp at he

lemma numCovered_le (a : U → V → ℝ) : numCoveredVertices a ≤ 2 * numEdges a := by
  classical
  unfold numCoveredVertices numEdges
  calc (Finset.univ.filter (fun q : U ⊕ V => ∃ e ∈ edges a, q = Sum.inl e.1 ∨ q = Sum.inr e.2)).card
      ≤ ((edges a).image (fun e => (Sum.inl e.1 : U ⊕ V)) ∪
          (edges a).image (fun e => (Sum.inr e.2 : U ⊕ V))).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨e, he, h | h⟩ := hq
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, h.symm⟩)
    _ ≤ ((edges a).image (fun e => (Sum.inl e.1 : U ⊕ V))).card +
          ((edges a).image (fun e => (Sum.inr e.2 : U ⊕ V))).card := Finset.card_union_le _ _
    _ ≤ (edges a).card + (edges a).card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (edges a).card := by ring

lemma cost_bound {a : U → V → ℝ} (ha : ∀ i j, 0 ≤ a i j) (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial .up a (f 0)) (hstep : ∀ t < k, LeximinStep a (f t) (f (t + 1))) :
    runCost a k ≤ 18 * numEdges a * numVertices U V ^ 3 := by
  have hk := (run_length f k h0 hstep).trans (Psi_le .up a (f 0))
  have hm := numEdges_pos ha h0
  have hc := numCovered_le a
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set n := numVertices U V
  set m := numEdges a
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    rw [this] at hk
    -- with no vertex there is no edge
    have : m = 0 := by
      have h1 : Fintype.card U = 0 := by unfold n numVertices at this; omega
      unfold m numEdges
      apply Finset.card_eq_zero.2
      apply Finset.eq_empty_of_forall_notMem
      intro e
      exact (Fintype.card_eq_zero_iff.1 h1).elim e.1
    omega
  unfold runCost classificationCost
  have hk' : k ≤ 2 * n ^ 2 + 4 * n + 1 := by nlinarith
  have e1 : (2 * m + numCoveredVertices a) * n ^ 3 ≤ 4 * m * n ^ 3 := by
    have : 2 * m + numCoveredVertices a ≤ 4 * m := by omega
    calc (2 * m + numCoveredVertices a) * n ^ 3 ≤ (4 * m) * n ^ 3 := Nat.mul_le_mul_right _ this
      _ = 4 * m * n ^ 3 := by ring
  have e2 : k * (m + n) ≤ (2 * n ^ 2 + 4 * n + 1) * (m + n) := Nat.mul_le_mul_right _ hk'
  have hn3 : n ≤ n ^ 3 := by nlinarith [Nat.pow_le_pow_right hn (show 1 ≤ 3 by norm_num)]
  have e3 : (2 * n ^ 2 + 4 * n + 1) * (m + n) ≤ 14 * m * n ^ 3 := by
    have h1 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have h4 : n ^ 3 = n * n ^ 2 := by ring
    nlinarith [Nat.mul_le_mul_left m h1, Nat.mul_le_mul_left m h2, Nat.mul_le_mul_left m hn3,
      Nat.mul_le_mul_right (n ^ 3) hm]
  calc (2 * m + numCoveredVertices a) * n ^ 3 + k * (m + n) ≤ 4 * m * n ^ 3 + 14 * m * n ^ 3 :=
        add_le_add e1 (e2.trans e3)
    _ = 18 * m * n ^ 3 := by ring

end FCI9

open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology

namespace FCI9

variable {U V : Type*} [Fintype U] [Fintype V]

/-- the value of a vertex (its profit) or of the clock (`none`) -/
def val (p : Payoff U V) (c : ℝ) : Option (U ⊕ V) → ℝ
  | none => c
  | some x => profit p x

/-- two payoff/clock pairs induce the same comparison pattern -/
def PatEq (a : U → V → ℝ) (p : Payoff U V) (c : ℝ) (p' : Payoff U V) (c' : ℝ) : Prop :=
  (∀ o1 o2, val p c o1 ≤ val p c o2 ↔ val p' c' o1 ≤ val p' c' o2) ∧
    ∀ e, IsFairlyPaid a p e ↔ IsFairlyPaid a p' e

section pattern
variable {a : U → V → ℝ} {p p' : Payoff U V} {c c' : ℝ}

lemma PatEq.prof_le (h : PatEq a p c p' c') (x y : U ⊕ V) :
    profit p' x ≤ profit p' y ↔ profit p x ≤ profit p y := (h.1 (some x) (some y)).symm

lemma PatEq.sgn_le (h : PatEq a p c p' c') (d : Dir) (x y : U ⊕ V) :
    d.sgn * profit p' x ≤ d.sgn * profit p' y ↔ d.sgn * profit p x ≤ d.sgn * profit p y := by
  cases d
  · simp only [Dir.sgn, one_mul]; exact h.prof_le _ _
  · simp only [Dir.sgn, neg_mul, one_mul, neg_le_neg_iff]; exact h.prof_le _ _

lemma PatEq.clock_eq (h : PatEq a p c p' c') (x : U ⊕ V) :
    profit p' x = c' ↔ profit p x = c := by
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (h.1 (some x) none).symm (h.1 none (some x)).symm

lemma PatEq.sgn_clock_le (h : PatEq a p c p' c') (d : Dir) (y : U ⊕ V) :
    d.sgn * c' ≤ d.sgn * profit p' y ↔ d.sgn * c ≤ d.sgn * profit p y := by
  cases d
  · simp only [Dir.sgn, one_mul]; exact (h.1 none (some y)).symm
  · simp only [Dir.sgn, neg_mul, one_mul, neg_le_neg_iff]; exact (h.1 (some y) none).symm

lemma extremeOn_iff (d : Dir) (C : Set (U ⊕ V)) (σ : Side) :
    ExtremeOn d a p C σ ↔ ∃ x ∈ C, sideOf x = σ ∧ IsEssential a x ∧
      ∀ y ∈ C, IsEssential a y → d.sgn * profit p x ≤ d.sgn * profit p y := by
  constructor
  · rintro ⟨m, ⟨-, hall⟩, x, hxC, hxs, hxe, hxm⟩
    exact ⟨x, hxC, hxs, hxe, fun y hy hye => by rw [hxm]; exact hall y hy hye⟩
  · rintro ⟨x, hxC, hxs, hxe, hall⟩
    exact ⟨profit p x, ⟨⟨x, hxC, hxe, rfl⟩, hall⟩, x, hxC, hxs, hxe, rfl⟩

lemma PatEq.extremeOn (h : PatEq a p c p' c') (d : Dir) (C : Set (U ⊕ V)) (σ : Side) :
    ExtremeOn d a p' C σ ↔ ExtremeOn d a p C σ := by
  simp only [extremeOn_iff, h.sgn_le]

lemma PatEq.extremeClock (h : PatEq a p c p' c') (d : Dir) (C : Set (U ⊕ V)) :
    IsExtremeValue d a p' C c' ↔ IsExtremeValue d a p C c := by
  unfold IsExtremeValue; simp only [h.clock_eq, h.sgn_clock_le]

lemma PatEq.fair (h : PatEq a p c p' c') (e : U × V) :
    IsFairlyPaid a p' e ↔ IsFairlyPaid a p e := (h.2 e).symm

end pattern

lemma anyEvent_congr {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V} (hT : s'.T = s.T)
    (hst : s'.status = s.status) (h : PatEq a s.pay s.clock s'.pay s'.clock) :
    AnyEvent d a s' ↔ AnyEvent d a s := by
  have hc : s'.comp = s.comp := by funext x; simp [AlgState.comp, hT]
  unfold AnyEvent BinReady SomeFullyRepaired IsLegitimate IsFullyRepaired ExtremeOnlyOn
  simp only [hc, hst, hT, h.extremeClock, h.extremeOn, h.fair]

/-! ### the breakpoint lemma -/

/-- the rate of a vertex or of the clock -/
noncomputable def rr (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Option (U ⊕ V) → ℝ
  | none => d.sgn
  | some x => rate d a s x

lemma val_adv (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (δ : ℝ) (o : Option (U ⊕ V)) :
    val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o =
      val s.pay s.clock o + rr d a s o * δ := by
  rcases o with _ | (i | j) <;> rfl

lemma ev_affine (c1 r1 c2 r2 δ : ℝ) (h : r1 = r2 ∨ c1 + r1 * δ ≠ c2 + r2 * δ) :
    ∀ᶠ t in 𝓝 δ, (c1 + r1 * δ ≤ c2 + r2 * δ ↔ c1 + r1 * t ≤ c2 + r2 * t) ∧
      (c1 + r1 * δ = c2 + r2 * δ ↔ c1 + r1 * t = c2 + r2 * t) := by
  rcases h with h | h
  · subst h
    exact Filter.Eventually.of_forall fun t =>
      ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩
  · have hc : Continuous fun t : ℝ => c1 + r1 * t := by fun_prop
    have hc2 : Continuous fun t : ℝ => c2 + r2 * t := by fun_prop
    rcases lt_or_gt_of_ne h with hl | hl
    · filter_upwards [hc.continuousAt.eventually_lt hc2.continuousAt hl] with t ht
      exact ⟨iff_of_true hl.le ht.le, iff_of_false h ht.ne⟩
    · filter_upwards [hc2.continuousAt.eventually_lt hc.continuousAt hl] with t ht
      exact ⟨iff_of_false (not_le.2 hl) (not_le.2 ht), iff_of_false h ht.ne'⟩

lemma breakpoint {d : Dir} {a : U → V → ℝ} {s : AlgState U V} {δ : ℝ} (hδ : 0 < δ)
    (hmid : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent d a (advanceBy d a s δ'))
    (hend : AnyEvent d a (advanceBy d a s δ)) :
    (∃ o1 o2, rr d a s o1 ≠ rr d a s o2 ∧
      val s.pay s.clock o1 + rr d a s o1 * δ = val s.pay s.clock o2 + rr d a s o2 * δ) ∨
    (∃ i j, rate d a s (Sum.inl i) + rate d a s (Sum.inr j) ≠ 0 ∧
      (s.pay.1 i + s.pay.2 j) + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * δ =
        a i j + 0 * δ) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have A : ∀ o1 o2, ∀ᶠ t in 𝓝 δ,
      (val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o1 ≤
          val (advanceBy d a s δ).pay (advanceBy d a s δ).clock o2 ↔
        val (advanceBy d a s t).pay (advanceBy d a s t).clock o1 ≤
          val (advanceBy d a s t).pay (advanceBy d a s t).clock o2) := by
    intro o1 o2
    simp only [val_adv]
    have := ev_affine (val s.pay s.clock o1) (rr d a s o1) (val s.pay s.clock o2) (rr d a s o2) δ
      (by
        by_cases h : rr d a s o1 = rr d a s o2
        · exact Or.inl h
        · exact Or.inr (h1 _ _ h))
    exact this.mono fun t ht => ht.1
  have B : ∀ e : U × V, ∀ᶠ t in 𝓝 δ,
      (IsFairlyPaid a (advanceBy d a s δ).pay e ↔ IsFairlyPaid a (advanceBy d a s t).pay e) := by
    rintro ⟨i, j⟩
    have := ev_affine (s.pay.1 i + s.pay.2 j) (rate d a s (Sum.inl i) + rate d a s (Sum.inr j))
      (a i j) 0 δ
      (by
        by_cases h : rate d a s (Sum.inl i) + rate d a s (Sum.inr j) = 0
        · exact Or.inl h
        · exact Or.inr (h2 _ _ h))
    refine this.mono fun t ht => ?_
    have e1 : ∀ u, IsFairlyPaid a (advanceBy d a s u).pay (i, j) ↔
        (s.pay.1 i + s.pay.2 j) + (rate d a s (Sum.inl i) + rate d a s (Sum.inr j)) * u =
          a i j + 0 * u := by
      intro u
      unfold IsFairlyPaid advanceBy
      dsimp only
      constructor <;> intro h <;> linarith
    rw [e1, e1]; exact ht.2
  have hev : ∀ᶠ t in 𝓝 δ, PatEq a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock := by
    have hA := Filter.eventually_all.2 fun o1 => Filter.eventually_all.2 (A o1)
    have hB := Filter.eventually_all.2 B
    filter_upwards [hA, hB] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  have hev' : ∀ᶠ t in 𝓝[<] δ, PatEq a (advanceBy d a s δ).pay (advanceBy d a s δ).clock
      (advanceBy d a s t).pay (advanceBy d a s t).clock ∧ t ∈ Set.Ioo 0 δ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hδ)
  obtain ⟨t, hP, ht⟩ := hev'.exists
  exact hmid t ht ((anyEvent_congr (s := advanceBy d a s δ) (s' := advanceBy d a s t)
    rfl rfl hP).2 hend)

end FCI9

open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology

namespace FCI9

variable {U V : Type*} [Fintype U] [Fintype V]

/-- `v ∈ (1/D) ℤ` and `|v| ≤ M` -/
def Grid (D : ℕ) (M : ℝ) (v : ℝ) : Prop := ∃ N : ℤ, v = N / D ∧ |v| ≤ M

lemma Grid.dbl {D : ℕ} {M v : ℝ} (h : Grid D M v) : Grid (D * 2) (4 * M) v := by
  obtain ⟨N, hv, hM⟩ := h
  refine ⟨2 * N, ?_, by linarith [abs_nonneg v]⟩
  rw [hv]; push_cast
  rw [mul_comm (D : ℝ) 2, mul_div_mul_left _ _ two_ne_zero]

lemma Grid.pow {D : ℕ} {M v : ℝ} (h : Grid D M v) (t : ℕ) : Grid (D * 2 ^ t) (M * 4 ^ t) v := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have := ih.dbl
    rw [show D * 2 ^ (t + 1) = D * 2 ^ t * 2 by ring, show M * 4 ^ (t + 1) = 4 * (M * 4 ^ t) by ring]
    exact this

lemma rate_int (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    ∃ z : ℤ, rate d a s x = z ∧ |z| ≤ 1 := by
  unfold rate
  split_ifs
  · cases d
    · exact ⟨1, by simp [Dir.sgn]⟩
    · exact ⟨-1, by simp [Dir.sgn]⟩
  · cases d
    · exact ⟨-1, by simp [Dir.sgn]⟩
    · exact ⟨1, by simp [Dir.sgn]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

lemma rr_int (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (o : Option (U ⊕ V)) :
    ∃ z : ℤ, rr d a s o = z ∧ |z| ≤ 1 := by
  rcases o with _ | x
  · cases d
    · exact ⟨1, by simp [rr, Dir.sgn]⟩
    · exact ⟨-1, by simp [rr, Dir.sgn]⟩
  · exact rate_int d a s x

lemma delta_grid {D : ℕ} {M δ : ℝ} {K β : ℤ} (hD : (D : ℝ) ≠ 0) (hβ : β ≠ 0) (hβ2 : |β| ≤ 2)
    (h : (β : ℝ) * δ = K / D) (hK : |(K : ℝ) / D| ≤ M) : Grid (D * 2) M δ := by
  have hβD : (β : ℝ) * δ * D = K := by rw [h, div_mul_cancel₀ _ hD]
  have habs : |(β : ℝ)| * |δ| ≤ M := by rw [← abs_mul, h]; exact hK
  have h1 : (1 : ℝ) ≤ |(β : ℝ)| := by
    have := Int.one_le_abs hβ
    rw [← Int.cast_abs]; exact_mod_cast this
  have hbd : |δ| ≤ M := by nlinarith [abs_nonneg δ]
  have hcases : β = -2 ∨ β = -1 ∨ β = 1 ∨ β = 2 := by
    rw [abs_le] at hβ2; omega
  have hD2 : ((D * 2 : ℕ) : ℝ) ≠ 0 := by push_cast; exact mul_ne_zero hD two_ne_zero
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨-K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination -hβD
  · refine ⟨-2 * K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination -2 * hβD
  · refine ⟨2 * K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination 2 * hβD
  · refine ⟨K, ?_, hbd⟩
    rw [eq_div_iff hD2]; push_cast at hβD ⊢; linear_combination hβD

lemma grid_move {D : ℕ} {M v δ r : ℝ} (hD : (D : ℝ) ≠ 0) (hv : Grid D M v)
    (hδ : Grid (D * 2) (3 * M) δ) (hr : ∃ z : ℤ, r = z ∧ |z| ≤ 1) :
    Grid (D * 2) (4 * M) (v + r * δ) := by
  obtain ⟨N, hvN, hvM⟩ := hv
  obtain ⟨N', hδN, hδM⟩ := hδ
  obtain ⟨z, rfl, hz⟩ := hr
  have hz' : |(z : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast hz
  refine ⟨2 * N + z * N', ?_, ?_⟩
  · rw [hvN, hδN]; push_cast
    field_simp
  · calc |v + z * δ| ≤ |v| + |(z : ℝ)| * |δ| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M + 1 * (3 * M) := by
          gcongr
      _ = 4 * M := by ring

/-- pay and clock of a non-advance step are unchanged; an advance step stays on the grid -/
lemma step_grid {d : Dir} {a : U → V → ℝ} {s s' : AlgState U V}
    (hstep : Step d a (fun _ => False) s s') {D : ℕ} {M : ℝ} (hD : (D : ℝ) ≠ 0)
    (ha : ∀ i j, Grid D M (a i j)) (hs : ∀ o, Grid D M (val s.pay s.clock o)) :
    ∀ o, Grid (D * 2) (4 * M) (val s'.pay s'.clock o) := by
  cases hstep with
  | activate x hx hm => exact fun o => (hs o).dbl
  | repaired x hx hf => exact fun o => (hs o).dbl
  | legitimate e z z' h =>
    have hp : (processEdge a s e z z').pay = s.pay ∧ (processEdge a s e z z').clock = s.clock := by
      unfold processEdge; dsimp only; split <;> exact ⟨rfl, rfl⟩
    rw [hp.1, hp.2]; exact fun o => (hs o).dbl
  | advance δ hrun hno hstop hδ hmid hend =>
    have hend' : AnyEvent d a (advanceBy d a s δ) := hend.resolve_right id
    have hmid' : ∀ δ' ∈ Set.Ioo 0 δ, ¬ AnyEvent d a (advanceBy d a s δ') :=
      fun δ' h => (hmid δ' h).1
    have hM : 0 ≤ M := (abs_nonneg _).trans (hs none).choose_spec.2
    have hδg : Grid (D * 2) (3 * M) δ := by
      rcases breakpoint hδ hmid' hend' with ⟨o1, o2, hne, heq⟩ | ⟨i, j, hne, heq⟩
      · obtain ⟨z1, hz1, hz1b⟩ := rr_int d a s o1
        obtain ⟨z2, hz2, hz2b⟩ := rr_int d a s o2
        obtain ⟨N1, h1, hb1⟩ := hs o1
        obtain ⟨N2, h2, hb2⟩ := hs o2
        refine delta_grid (K := N2 - N1) (β := z1 - z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; congr 1; omega
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, ← h1, ← h2, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, ← h1, ← h2]
          calc |val s.pay s.clock o2 - val s.pay s.clock o1|
              ≤ |val s.pay s.clock o2| + |val s.pay s.clock o1| := abs_sub _ _
            _ ≤ 3 * M := by linarith
      · obtain ⟨z1, hz1, hz1b⟩ := rate_int d a s (Sum.inl i)
        obtain ⟨z2, hz2, hz2b⟩ := rate_int d a s (Sum.inr j)
        obtain ⟨N1, h1, hb1⟩ := hs (some (Sum.inl i))
        obtain ⟨N2, h2, hb2⟩ := hs (some (Sum.inr j))
        obtain ⟨N3, h3, hb3⟩ := ha i j
        simp only [val, profit, Sum.elim_inl, Sum.elim_inr] at h1 h2 hb1 hb2
        refine delta_grid (K := N3 - N1 - N2) (β := z1 + z2) hD ?_ ?_ ?_ ?_
        · intro h0; apply hne; rw [hz1, hz2]; push_cast; exact_mod_cast h0
        · rw [abs_le] at hz1b hz2b ⊢; constructor <;> omega
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3, ← hz1, ← hz2]; linarith
        · push_cast; rw [sub_div, sub_div, ← h1, ← h2, ← h3]
          calc |a i j - s.pay.1 i - s.pay.2 j| ≤ |a i j| + |s.pay.1 i| + |s.pay.2 j| := by
                have := abs_sub (a i j - s.pay.1 i) (s.pay.2 j)
                have := abs_sub (a i j) (s.pay.1 i)
                linarith
            _ ≤ 3 * M := by linarith
    intro o
    rw [val_adv]
    exact grid_move hD (hs o) hδg (rr_int d a s o)

end FCI9

open Finset AssignmentGame.CoreLP FairCoreImputations Filter Topology

namespace FCI9

lemma input_grid (q : ℚ) (D : ℕ) (hD : 0 < D) (hdvd : q.den ∣ D) (L : ℕ) (hL : bitSize q ≤ L) :
    Grid D (2 ^ L) (q : ℝ) := by
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.num * c, ?_, ?_⟩
  · rw [hc, Rat.cast_def]; push_cast
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    field_simp
  · have hnum : |(q : ℝ)| ≤ q.num.natAbs := by
      rw [Rat.cast_def, abs_div]
      have h1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
      rw [abs_of_pos (by positivity : (0 : ℝ) < q.den)]
      have : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      exact div_le_self (by positivity) h1
    have h2 : q.num.natAbs < 2 ^ L := by
      have : Nat.size q.num.natAbs ≤ L := by unfold bitSize at hL; omega
      calc _ < 2 ^ Nat.size _ := Nat.lt_size_self _
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) this
    calc |(q : ℝ)| ≤ q.num.natAbs := hnum
      _ ≤ 2 ^ L := by exact_mod_cast h2.le

lemma grid_rat {D : ℕ} (hD : 0 < D) {M v : ℝ} (h : Grid D M v) :
    ∃ q : ℚ, v = q ∧ (q.num.natAbs : ℝ) ≤ M * D ∧ q.den ≤ D := by
  obtain ⟨N, hv, hM⟩ := h
  set q : ℚ := (N : ℚ) / D with hqdef
  have hvq : v = q := by rw [hv, hqdef]; push_cast; rfl
  have hdD : q.den ≤ D := by
    have hqe : Rat.divInt N D = q := by rw [Rat.divInt_eq_div, hqdef, Int.cast_natCast]
    have := Rat.den_dvd N D
    rw [hqe] at this
    have := Int.le_of_dvd (by exact_mod_cast hD) this
    exact_mod_cast this
  refine ⟨q, hvq, ?_, ?_⟩
  · have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have e : (q.num : ℝ) = (q : ℝ) * q.den := by rw [Rat.cast_def]; field_simp
    have : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this, e, abs_mul, ← hvq, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den)]
    have : (q.den : ℝ) ≤ D := by exact_mod_cast hdD
    exact mul_le_mul hM this (by positivity) ((abs_nonneg _).trans hM)
  · exact hdD

lemma bitSize_of_grid {D L t : ℕ} (hD : 0 < D) (hDL : D ≤ 2 ^ L * 2 ^ t) {v : ℝ}
    (h : Grid D (2 ^ L * 4 ^ t) v) : ∃ q : ℚ, v = q ∧ bitSize q ≤ 3 * L + 4 * t + 2 := by
  obtain ⟨q, hq, hnum, hden⟩ := grid_rat hD h
  have h4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  have hn : q.num.natAbs ≤ 2 ^ (2 * L + 3 * t) := by
    have h1 : q.num.natAbs ≤ 2 ^ L * 4 ^ t * D := by exact_mod_cast hnum
    calc q.num.natAbs ≤ 2 ^ L * 4 ^ t * D := h1
      _ ≤ 2 ^ L * 4 ^ t * (2 ^ L * 2 ^ t) := Nat.mul_le_mul_left _ hDL
      _ = 2 ^ (2 * L + 3 * t) := by rw [h4, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hs1 : Nat.size q.num.natAbs ≤ 2 * L + 3 * t + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hs2 : Nat.size q.den ≤ L + t + 1 := by
    apply Nat.size_le.2
    calc q.den ≤ 2 ^ L * 2 ^ t := hden.trans hDL
      _ = 2 ^ (L + t) := (pow_add _ _ _).symm
      _ < 2 ^ (L + t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact ⟨q, hq, by unfold bitSize; omega⟩

lemma den_le_pow (q : ℚ) : q.den ≤ 2 ^ bitSize q :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold bitSize; omega))

variable {U V : Type*} [Fintype U] [Fintype V]

lemma prod_den_le {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∏ i, (g i).den ≤ 2 ^ ∑ i, bitSize (g i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => den_le_pow (g i)

lemma run_bits {a : U → V → ℝ} (f : ℕ → AlgState U V) (k : ℕ)
    (h0 : IsInitial .up a (f 0)) (hstep : ∀ t < k, LeximinStep a (f t) (f (t + 1)))
    (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)) (haq : ∀ i j, a i j = (aq i j : ℝ))
    (hp0 : (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ)))) :
    ∀ t ≤ k, ∀ o, ∃ q : ℚ, val (f t).pay (f t).clock o = q ∧
      bitSize q ≤ 3 * inputBitSize aq p0 + 4 * t + 2 := by
  set L := inputBitSize aq p0
  set D0 := (∏ i, ∏ j, (aq i j).den) * (∏ i, (p0.1 i).den) * (∏ j, (p0.2 j).den) with hD0
  have hD0pos : 0 < D0 := by
    apply Nat.mul_pos (Nat.mul_pos _ _) _
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (aq i j).den_pos
    · exact Finset.prod_pos fun i _ => (p0.1 i).den_pos
    · exact Finset.prod_pos fun j _ => (p0.2 j).den_pos
  have hD0L : D0 ≤ 2 ^ L := by
    have e1 : ∏ i, ∏ j, (aq i j).den ≤ 2 ^ ∑ i, ∑ j, bitSize (aq i j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' fun i _ => prod_den_le (aq i)
    have e2 := prod_den_le p0.1
    have e3 := prod_den_le p0.2
    calc D0 ≤ 2 ^ (∑ i, ∑ j, bitSize (aq i j)) * 2 ^ (∑ i, bitSize (p0.1 i)) *
          2 ^ (∑ j, bitSize (p0.2 j)) := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
      _ = 2 ^ (∑ i, ∑ j, bitSize (aq i j) + ∑ i, bitSize (p0.1 i) + ∑ j, bitSize (p0.2 j)) := by
          rw [pow_add, pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by unfold L inputBitSize; omega)
  have hD0r : ((D0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD0pos.ne'
  -- the input lies on the grid
  have ha : ∀ i j, Grid D0 (2 ^ L) (a i j) := by
    intro i j
    rw [haq]
    refine input_grid _ _ hD0pos ?_ _ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((Finset.dvd_prod_of_mem (fun j => (aq i j).den) (mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ j, (aq i j).den) (mem_univ i))) _) _
    · have h1 : bitSize (aq i j) ≤ ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun j => bitSize (aq i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 : ∑ j, bitSize (aq i j) ≤ ∑ i, ∑ j, bitSize (aq i j) :=
        Finset.single_le_sum (f := fun i => ∑ j, bitSize (aq i j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
      unfold L inputBitSize; omega
  have hp : ∀ x, Grid D0 (2 ^ L) (profit (f 0).pay x) := by
    rintro (i | j)
    · show Grid D0 (2 ^ L) ((f 0).pay.1 i)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun i => (p0.1 i).den) (mem_univ i)) _) _
      · have h1 : bitSize (p0.1 i) ≤ ∑ i, bitSize (p0.1 i) :=
          Finset.single_le_sum (f := fun i => bitSize (p0.1 i)) (fun _ _ => Nat.zero_le _)
            (mem_univ i)
        unfold L inputBitSize; omega
    · show Grid D0 (2 ^ L) ((f 0).pay.2 j)
      rw [hp0]
      refine input_grid _ _ hD0pos ?_ _ ?_
      · exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun j => (p0.2 j).den) (mem_univ j)) _
      · have h1 : bitSize (p0.2 j) ≤ ∑ j, bitSize (p0.2 j) :=
          Finset.single_le_sum (f := fun j => bitSize (p0.2 j)) (fun _ _ => Nat.zero_le _)
            (mem_univ j)
        unfold L inputBitSize; omega
  have hinit : ∀ o, Grid D0 (2 ^ L) (val (f 0).pay (f 0).clock o) := by
    rintro (_ | x)
    · obtain ⟨⟨x, -, -, hx⟩, -⟩ := h0.2.1
      show Grid D0 (2 ^ L) (f 0).clock
      rw [← hx]; exact hp x
    · exact hp x
  have key : ∀ t ≤ k, ∀ o, Grid (D0 * 2 ^ t) (2 ^ L * 4 ^ t) (val (f t).pay (f t).clock o) := by
    intro t
    induction t with
    | zero => intro _; simpa using hinit
    | succ t ih =>
      intro ht
      have hs := ih (by omega)
      have hD : ((D0 * 2 ^ t : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have := step_grid (hstep t (by omega)) hD (fun i j => (ha i j).pow t) hs
      rw [show D0 * 2 ^ (t + 1) = D0 * 2 ^ t * 2 by ring,
        show (2 : ℝ) ^ L * 4 ^ (t + 1) = 4 * (2 ^ L * 4 ^ t) by ring]
      exact this
  intro t ht o
  exact bitSize_of_grid (Nat.mul_pos hD0pos (by positivity)) (Nat.mul_le_mul_right _ hD0L)
    (key t ht o)

end FCI9

open FairCoreImputations in
theorem solution : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) →
    ∀ (f : ℕ → AlgState U V) (k : ℕ), IsInitial .up a (f 0) →
      (∀ t < k, LeximinStep a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by
  refine ⟨100, ?_⟩
  intro U V _ _ a ha f k h0 hstep
  refine ⟨(FCI9.cost_bound ha f k h0 hstep).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))), ?_⟩
  intro aq p0 haq hp0 t ht
  have hk := (FCI9.run_length f k h0 hstep).trans (FCI9.Psi_le .up a (f 0))
  have hN : Fintype.card (U ⊕ V) = numVertices U V := by
    unfold numVertices; exact Fintype.card_sum
  rw [hN] at hk
  set L := inputBitSize aq p0
  have hNL : numVertices U V ≤ L := by unfold L inputBitSize; omega
  have hbound : 3 * L + 4 * t + 2 ≤ 100 * (L + 1) ^ 100 := by
    have h1 : 3 * L + 4 * t + 2 ≤ 19 * (L + 1) ^ 2 := by
      have : t ≤ 2 * ((L + 1) * L + L) + 1 := by
        have := Nat.mul_le_mul hNL (Nat.add_le_add_right hNL 1)
        nlinarith
      nlinarith
    have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hb := FCI9.run_bits f k h0 hstep aq p0 haq hp0 t ht
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨q, hq, hbq⟩ := hb (some x)
    exact ⟨q, hq, hbq.trans hbound⟩
  · obtain ⟨q, hq, hbq⟩ := hb none
    exact ⟨q, hq, hbq.trans hbound⟩
