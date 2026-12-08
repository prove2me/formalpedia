-- Prove2me | solution 1 for SymmetricDepthHierarchy.ConstantDepth.full_tree_forestwidth
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T04:30:56.032822+00:00
-- url     : https://prove2.me/submissions/900015ec-ab9f-497d-b008-c83c211579ce

import Mathlib
import Definitions.hex_38.hex_bd.Def_SymmetricDepthHierarchy_ConstantDepth_Pattern
import Definitions.hex_53.hex_2a.Def_SymmetricDepthHierarchy_ConstantDepth_Forestwidth

open scoped Classical

noncomputable section
namespace SD34
open SymmetricDepthHierarchy.ConstantDepth

/-! ### Generic facts about rooted trees -/

section RT
variable {T : Type} (R : RootedTree T)

lemma level_pos {t : T} (h : t ≠ R.root) : 0 < R.level t := by
  rw [R.level_parent t h]; omega

lemma ne_root_of_level {t : T} (h : 0 < R.level t) : t ≠ R.root := by
  rintro rfl; rw [R.level_root] at h; omega

lemma level_iter (t : T) : ∀ i, i ≤ R.level t → R.level (R.parent^[i] t) + i = R.level t := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hne : R.parent^[i] t ≠ R.root := ne_root_of_level R (by omega)
    have := R.level_parent _ hne
    omega

/-- The ancestor of `t` at level `1`. -/
def branch (t : T) : T := R.parent^[R.level t - 1] t

lemma level_branch {t : T} (h : t ≠ R.root) : R.level (branch R t) = 1 := by
  have hp := level_pos R h
  have := level_iter R t (R.level t - 1) (by omega)
  unfold branch; omega

lemma branch_ne_root {t : T} (h : t ≠ R.root) : branch R t ≠ R.root :=
  ne_root_of_level R (by rw [level_branch R h]; omega)

lemma branch_of_level_one {t : T} (h : R.level t = 1) : branch R t = t := by
  unfold branch; rw [h]; rfl

lemma branch_parent {s : T} (hs : s ≠ R.root) (ht : R.parent s ≠ R.root) :
    branch R s = branch R (R.parent s) := by
  have h1 := R.level_parent s hs
  have h2 := level_pos R ht
  obtain ⟨m, hm⟩ : ∃ m, R.level (R.parent s) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
  unfold branch
  rw [h1, hm]
  simp [Function.iterate_succ_apply]

lemma branch_adj {s t : T} (hs : s ≠ R.root) (ht : t ≠ R.root) (h : R.graph.Adj s t) :
    branch R s = branch R t := by
  rw [RootedTree.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨_, h2⟩ | ⟨_, h2⟩
  · subst h2; exact branch_parent R hs ht
  · subst h2; exact (branch_parent R ht hs).symm

lemma branch_const (P : Set T) (hP : (R.graph.induce P).Connected) (hroot : R.root ∉ P)
    {s t : T} (hs : s ∈ P) (ht : t ∈ P) : branch R s = branch R t := by
  have main : ∀ q : P, (R.graph.induce P).Reachable ⟨s, hs⟩ q → branch R s = branch R q.1 := by
    intro q hq
    rw [SimpleGraph.reachable_iff_reflTransGen] at hq
    induction hq with
    | refl => rfl
    | @tail b d _ hab ih =>
      rw [ih]
      exact branch_adj R (fun h => hroot (h ▸ b.2)) (fun h => hroot (h ▸ d.2)) hab
  exact main ⟨t, ht⟩ (hP.preconnected _ _)

lemma eq_root_of_level_zero {t : T} (h : R.level t = 0) : t = R.root := by
  by_contra hne; have := level_pos R hne; omega

lemma par_mem {c : T} (hc : c ≠ R.root ∧ branch R c = c) (t : T)
    (ht : t ≠ R.root ∧ branch R t = c) (htc : t ≠ c) :
    R.parent t ≠ R.root ∧ branch R (R.parent t) = c := by
  have hl : R.level t ≠ 1 := fun h => htc (by rw [← ht.2, branch_of_level_one R h])
  have hp := level_pos R ht.1
  have h1 := R.level_parent t ht.1
  have hne : R.parent t ≠ R.root := ne_root_of_level R (by omega)
  exact ⟨hne, by rw [← branch_parent R ht.1 hne]; exact ht.2⟩

/-- The subtree hanging below the level-one node `c`, rerooted at `c`. -/
def subTree {c : T} (hc : c ≠ R.root ∧ branch R c = c) :
    RootedTree {t : T // t ≠ R.root ∧ branch R t = c} where
  root := ⟨c, hc⟩
  parent t := if h : t.1 = c then ⟨c, hc⟩ else ⟨R.parent t.1, par_mem R hc t.1 t.2 h⟩
  level t := R.level t.1 - 1
  level_root := by
    show R.level c - 1 = 0
    rw [← hc.2, level_branch R hc.1]
  level_parent t ht := by
    have htc : t.1 ≠ c := fun h => ht (Subtype.ext h)
    rw [dif_neg htc]
    have h1 := R.level_parent t.1 t.2.1
    have h2 := level_pos R (par_mem R hc t.1 t.2 htc).1
    show R.level t.1 - 1 = R.level (R.parent t.1) - 1 + 1
    omega

end RT

/-! ### The full tree -/

variable {Δ k : ℕ}

lemma tv_ext {x y : TreeVertex Δ k} (h : x.2.toList = y.2.toList) : x = y := by
  obtain ⟨⟨i, hi⟩, ⟨l, hl⟩⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨m, hm⟩⟩ := y
  change l = m at h
  subst h
  have : i = j := hl.symm.trans hm
  subst this; rfl

lemma tadj {x y : TreeVertex Δ k} : (fullTree Δ k).Adj x y ↔ x ≠ y ∧
    ((∃ a, y.2.toList = x.2.toList ++ [a]) ∨ ∃ a, x.2.toList = y.2.toList ++ [a]) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The parent word (the root word is its own parent). -/
def px (x : TreeVertex Δ k) : TreeVertex Δ k :=
  ⟨⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩,
    ⟨x.2.toList.dropLast, by simp [List.Vector.toList_length]⟩⟩

lemma px_list (x : TreeVertex Δ k) : (px x).2.toList = x.2.toList.dropLast := rfl

lemma px_of {u v : TreeVertex Δ k} {a : Fin k} (h : v.2.toList = u.2.toList ++ [a]) :
    px v = u :=
  tv_ext (by rw [px_list, h, List.dropLast_concat])

lemma px_self {x : TreeVertex Δ k} (h : x.1.val = 0) : px x = x := by
  apply tv_ext
  have hl : x.2.toList = [] := List.eq_nil_of_length_eq_zero (by simp [h])
  rw [px_list, hl]; rfl

lemma px_ne {x : TreeVertex Δ k} (h : x.1.val ≠ 0) : px x ≠ x := by
  intro he
  have := congrArg (fun y : TreeVertex Δ k => y.1.val) he
  simp [px] at this; omega

lemma px_adj (x : TreeVertex Δ k) (h : x.1.val ≠ 0) : (fullTree Δ k).Adj (px x) x := by
  rw [tadj]
  refine ⟨px_ne h, Or.inl ⟨x.2.toList.getLast ?_, ?_⟩⟩
  · intro hn; apply h; have h2 := x.2.toList_length; rw [hn] at h2; exact h2.symm
  · rw [px_list, List.dropLast_append_getLast]

/-! ### Part 1: `fw_{Δ+1}(T_{Δ,k}) = 1` -/

def R1 (Δ k : ℕ) : RootedTree (Option (TreeVertex Δ k)) where
  root := none
  parent t := match t with
    | none => none
    | some x => if x.1.val = 0 then none else some (px x)
  level t := match t with
    | none => 0
    | some x => x.1.val + 1
  level_root := rfl
  level_parent t ht := by
    match t with
    | none => exact absurd rfl ht
    | some x =>
      by_cases h : x.1.val = 0
      · simp [h]
      · simp only [h, if_false]
        show x.1.val + 1 = (x.1.val - 1) + 1 + 1
        omega

def bag1 : Option (TreeVertex Δ k) → Finset (TreeVertex Δ k)
  | none => ∅
  | some x => {x, px x}

lemma mem_bag1 {v : TreeVertex Δ k} {t : Option (TreeVertex Δ k)} :
    v ∈ bag1 t ↔ ∃ y, t = some y ∧ (v = y ∨ v = px y) := by
  cases t with
  | none => simp [bag1]
  | some y => simp [bag1]

lemma conn1 (v : TreeVertex Δ k) :
    ((R1 Δ k).graph.induce {t | v ∈ bag1 t}).Connected := by
  have hv : some v ∈ {t | v ∈ bag1 t} := by simp [bag1]
  have reach : ∀ p : {t | v ∈ bag1 t}, ((R1 Δ k).graph.induce {t | v ∈ bag1 t}).Reachable
      ⟨some v, hv⟩ p := by
    rintro ⟨p, hp⟩
    obtain ⟨y, rfl, hy | hy⟩ := mem_bag1.mp hp
    · subst hy; rfl
    · by_cases hyv : y = v
      · subst hyv; rfl
      have hy0 : y.1.val ≠ 0 := fun h0 => hyv (by rw [hy, px_self h0])
      apply SimpleGraph.Adj.reachable
      show (R1 Δ k).graph.Adj (some v) (some y)
      rw [RootedTree.graph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hyv (Option.some_injective _ h).symm, Or.inr ⟨by simp [R1], ?_⟩⟩
      show (if y.1.val = 0 then none else some (px y)) = some v
      rw [if_neg hy0, hy]
  haveI : Nonempty {t | v ∈ bag1 t} := ⟨⟨some v, hv⟩⟩
  exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

def D1 (Δ k : ℕ) : TreeDecomp (fullTree Δ k) (Option (TreeVertex Δ k)) :=
  { R1 Δ k with
    bag := bag1
    cover_vertex := fun v => ⟨some v, by simp [bag1]⟩
    cover_edge := by
      intro u v h
      rw [tadj] at h
      rcases h.2 with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨some v, by simp [bag1, px_of ha]⟩
      · exact ⟨some u, by simp [bag1, px_of ha]⟩
    connected := conn1 }

lemma part1_upper (Δ k : ℕ) : FWLe (fullTree Δ k) (Δ + 1) 1 := by
  refine ⟨_, inferInstance, D1 Δ k, ?_, rfl, ?_⟩
  · intro t
    cases t with
    | none => show 0 ≤ Δ + 1; omega
    | some x => show x.1.val + 1 ≤ Δ + 1; have := x.1.isLt; omega
  · intro t
    cases t with
    | none => simp [D1, bag1]
    | some x => exact (Finset.card_insert_le _ _).trans (by simp)

lemma part1_lower (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (D' : ℕ) :
    ¬ FWLe (fullTree Δ k) D' 0 := by
  rintro ⟨T, _, D, _, _, hcard⟩
  let x0 : TreeVertex Δ k := ⟨⟨0, by omega⟩, ⟨[], rfl⟩⟩
  let x1 : TreeVertex Δ k := ⟨⟨1, by omega⟩, ⟨[⟨0, hk⟩], rfl⟩⟩
  have hadj : (fullTree Δ k).Adj x0 x1 := by
    rw [tadj]
    refine ⟨fun h => ?_, Or.inl ⟨⟨0, hk⟩, rfl⟩⟩
    have := congrArg (fun y : TreeVertex Δ k => y.1.val) h
    simp [x0, x1] at this
  obtain ⟨t, h0, h1⟩ := D.cover_edge _ _ hadj
  have := Finset.card_le_one.mp (hcard t) _ h0 _ h1
  exact hadj.ne this

/-! ### Part 2: `fw_Δ(T_{Δ,k}) ≥ k − 1` -/

/-- Shift a word of `T_{Δ,k}` into the subtree of `T_{Δ+1,k}` below the letter `a`. -/
def shift (a : Fin k) (u : TreeVertex Δ k) : TreeVertex (Δ + 1) k :=
  ⟨⟨u.1.val + 1, by have := u.1.isLt; omega⟩, ⟨a :: u.2.toList, by simp⟩⟩

lemma shift_list (a : Fin k) (u : TreeVertex Δ k) : (shift a u).2.toList = a :: u.2.toList :=
  rfl

lemma shift_inj (a : Fin k) : Function.Injective (shift (Δ := Δ) a) := by
  intro u v h
  apply tv_ext
  have := congrArg (fun y : TreeVertex (Δ + 1) k => y.2.toList) h
  simp only [shift_list, List.cons.injEq, true_and] at this
  exact this

lemma shift_adj (a : Fin k) {u v : TreeVertex Δ k} (h : (fullTree Δ k).Adj u v) :
    (fullTree (Δ + 1) k).Adj (shift a u) (shift a v) := by
  rw [tadj] at h ⊢
  refine ⟨fun he => h.1 (shift_inj a he), ?_⟩
  rcases h.2 with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨b, by rw [shift_list, shift_list, hb]; rfl⟩
  · exact Or.inr ⟨b, by rw [shift_list, shift_list, hb]; rfl⟩

/-- Restricting a decomposition to the subtree below a level-one node `c`. -/
lemma restrict {W W' : Type} [Fintype W'] {G : SimpleGraph W} {G' : SimpleGraph W'}
    {T : Type} [Fintype T] (D : TreeDecomp G T) (Δ w : ℕ)
    (hlev : ∀ t, D.level t ≤ Δ + 1) (hcard : ∀ t, (D.bag t).card ≤ w + 1)
    (c : T) (hc : c ≠ D.root ∧ branch D.toRootedTree c = c)
    (e : W' → W) (he : Function.Injective e) (hhom : ∀ u v, G'.Adj u v → G.Adj (e u) (e v))
    (hsub : ∀ u t, e u ∈ D.bag t → t ≠ D.root ∧ branch D.toRootedTree t = c)
    (hS : ∀ u, e u ∉ D.bag c) : FWLe G' Δ w := by
  set R := D.toRootedTree with hR
  let R' := subTree R hc
  let S := {t : T // t ≠ R.root ∧ branch R t = c}
  have hrootc : R.parent c = R.root := by
    apply eq_root_of_level_zero
    have h1 := R.level_parent c hc.1
    have : R.level c = 1 := by rw [← hc.2]; exact level_branch R hc.1
    omega
  let bag' : S → Finset W' := fun t => Finset.univ.filter (fun u => e u ∈ D.bag t.1)
  have adj' : ∀ s t : S, R.graph.Adj s.1 t.1 → R'.graph.Adj s t := by
    intro s t h
    rw [RootedTree.graph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun he => h.1 (congrArg Subtype.val he), ?_⟩
    have key : ∀ a b : S, R.parent a.1 = b.1 → a ≠ R'.root ∧ R'.parent a = b := by
      intro a b hab
      have hac : a.1 ≠ c := by
        intro h'; rw [h', hrootc] at hab; exact b.2.1 hab.symm
      refine ⟨fun h' => hac (congrArg Subtype.val h'), ?_⟩
      show (if h : a.1 = c then _ else _) = b
      rw [dif_neg hac]; exact Subtype.ext hab
    rcases h.2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl (key s t h2)
    · exact Or.inr (key t s h2)
  let D' : TreeDecomp G' S :=
    { R' with
      bag := bag'
      cover_vertex := by
        intro v
        obtain ⟨t, ht⟩ := D.cover_vertex (e v)
        exact ⟨⟨t, hsub v t ht⟩, by simp [bag', ht]⟩
      cover_edge := by
        intro u v h
        obtain ⟨t, hu, hv⟩ := D.cover_edge _ _ (hhom u v h)
        exact ⟨⟨t, hsub u t hu⟩, by simp [bag', hu], by simp [bag', hv]⟩
      connected := by
        intro x
        let φ : (R.graph.induce {t | e x ∈ D.bag t}) →g
            (R'.graph.induce {t : S | x ∈ bag' t}) :=
          { toFun := fun t => ⟨⟨t.1, hsub x t.1 t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
            map_rel' := fun {a b} h => adj' _ _ h }
        refine (D.connected (e x)).map φ ?_
        rintro ⟨t, ht⟩
        exact ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, rfl⟩ }
  refine ⟨S, inferInstance, D', ?_, ?_, ?_⟩
  · intro t
    show R.level t.1 - 1 ≤ Δ
    have := hlev t.1; omega
  · show bag' ⟨c, hc⟩ = ∅
    ext u; simp [bag', hS u]
  · intro t
    show (bag' t).card ≤ w + 1
    refine le_trans ?_ (hcard t.1)
    refine Finset.card_le_card_of_injOn e ?_ he.injOn
    intro u hu; simpa [bag'] using hu

theorem claim (k : ℕ) : ∀ Δ w, w + 2 ≤ k → ¬ FWLe (fullTree Δ k) Δ w := by
  intro Δ
  induction Δ with
  | zero =>
    rintro w _ ⟨T, _, D, hlev, hroot, _⟩
    obtain ⟨t, ht⟩ := D.cover_vertex ⟨⟨0, by omega⟩, ⟨[], rfl⟩⟩
    have : t = D.root := eq_root_of_level_zero D.toRootedTree (by have := hlev t; omega)
    subst this; rw [hroot] at ht; simp at ht
  | succ Δ ih =>
    rintro w hw ⟨T, _, D, hlev, hroot, hcard⟩
    set R := D.toRootedTree with hR
    have hnr : ∀ x t, x ∈ D.bag t → t ≠ R.root := by
      rintro x t h rfl; rw [hroot] at h; simp at h
    have ha : ∀ x t t', x ∈ D.bag t → x ∈ D.bag t' → branch R t = branch R t' :=
      fun x t t' h h' =>
        branch_const R {t | x ∈ D.bag t} (D.connected x) (by simp [hroot]) h h'
    let x0 : TreeVertex (Δ + 1) k := ⟨⟨0, by omega⟩, ⟨[], rfl⟩⟩
    obtain ⟨t0, ht0⟩ := D.cover_vertex x0
    set c := branch R t0 with hcdef
    have key : ∀ n, ∀ x : TreeVertex (Δ + 1) k, x.1.val = n → ∀ t, x ∈ D.bag t →
        branch R t = c := by
      intro n
      induction n with
      | zero =>
        intro x hx t ht
        have : x = x0 := tv_ext (List.eq_nil_of_length_eq_zero (by simp [hx]))
        subst this; exact ha _ _ _ ht ht0
      | succ n ihn =>
        intro x hx t ht
        obtain ⟨t1, h1, h2⟩ := D.cover_edge _ _ (px_adj x (by omega))
        rw [ha x t t1 ht h2]
        exact ihn (px x) (by show x.1.val - 1 = n; omega) t1 h1
    have hc : c ≠ R.root ∧ branch R c = c :=
      ⟨branch_ne_root R (hnr _ _ ht0), branch_of_level_one R (level_branch R (hnr _ _ ht0))⟩
    obtain ⟨a, ha'⟩ : ∃ a : Fin k, ∀ x ∈ D.bag c, x.2.toList.head? ≠ some a := by
      by_contra hcon
      push Not at hcon
      choose f hf1 hf2 using hcon
      have hinj : Function.Injective f := fun a b h => by
        have h1 := hf2 a; rw [h, hf2 b] at h1; exact (Option.some_injective _ h1).symm
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := D.bag c)
        (by intro a _; exact hf1 a) hinj.injOn
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have := hcard c; omega
    have hres := restrict (G' := fullTree Δ k) D Δ w hlev hcard c hc (shift a) (shift_inj a)
      (fun u v h => shift_adj a h)
      (fun u t h => ⟨hnr _ _ h, key _ _ rfl t h⟩)
      (fun u h => ha' _ h (by rw [shift_list]; rfl))
    exact ih w hw hres

end SD34
end

open SymmetricDepthHierarchy.ConstantDepth in
theorem solution (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) :
    forestwidth (Δ + 1) (fullTree Δ k) = 1 ∧
      (k : ℕ∞) ≤ forestwidth Δ (fullTree Δ k) + 1 := by
  refine ⟨?_, ?_⟩
  · have h1 := SD34.part1_upper Δ k
    have h0 := SD34.part1_lower Δ k hΔ hk (Δ + 1)
    unfold forestwidth
    apply le_antisymm
    · exact sInf_le ⟨1, h1, Nat.cast_one⟩
    · apply le_sInf
      rintro _ ⟨w, hw, rfl⟩
      have : w ≠ 0 := by rintro rfl; exact h0 hw
      show (1 : ℕ∞) ≤ (w : ℕ∞)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have hle : ((k - 1 : ℕ) : ℕ∞) ≤ forestwidth Δ (fullTree Δ k) := by
      unfold forestwidth
      apply le_sInf
      rintro _ ⟨w, hw, rfl⟩
      have : ¬ (w + 2 ≤ k) := fun h => SD34.claim k Δ w h hw
      show ((k - 1 : ℕ) : ℕ∞) ≤ (w : ℕ∞)
      exact_mod_cast (by omega : k - 1 ≤ w)
    calc (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by
          rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel hk]
      _ ≤ _ := add_le_add hle le_rfl

