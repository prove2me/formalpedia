-- Prove2me | solution 1 for LefebvreVariations.ringel_eight_edges
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T15:00:58.257314+00:00
-- url     : https://prove2.me/submissions/d569b7a7-e094-4907-ac76-de9957081857

import Mathlib

set_option autoImplicit false

section RingelHelpers

/-! ## Part A. Unlabeled rooted trees, canonical ordering, and memoized enumeration -/

private inductive RTree where
  | node : List RTree → RTree

mutual
  private def RTree.bits : RTree → List Bool
    | .node cs => false :: RTree.bitsList cs ++ [true]
  private def RTree.bitsList : List RTree → List Bool
    | [] => []
    | c :: cs => RTree.bits c ++ RTree.bitsList cs
end

private def RTree.code (t : RTree) : ℕ :=
  (RTree.bits t).foldl (fun acc b => 2 * acc + if b then 1 else 0) 1

mutual
  private def RTree.size : RTree → ℕ
    | .node cs => 1 + RTree.sizeList cs
  private def RTree.sizeList : List RTree → ℕ
    | [] => 0
    | c :: cs => RTree.size c + RTree.sizeList cs
end

private lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [RTree.size]

mutual
  private def RTree.IsCanon : RTree → Prop
    | .node cs => List.Pairwise (fun a b => a.code ≤ b.code) cs ∧ RTree.IsCanonList cs
  private def RTree.IsCanonList : List RTree → Prop
    | [] => True
    | c :: cs => c.IsCanon ∧ RTree.IsCanonList cs
end

private lemma isCanonList_of_forall : ∀ l : List RTree, (∀ c ∈ l, c.IsCanon) → RTree.IsCanonList l
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), isCanonList_of_forall cs (fun x hx => h x (by simp [hx]))⟩

mutual
  private def RTree.edgesAux : RTree → ℕ → ℕ → (List (ℕ × ℕ) × ℕ)
    | .node cs, rootId, nextId => RTree.edgesList cs rootId nextId
  private def RTree.edgesList : List RTree → ℕ → ℕ → (List (ℕ × ℕ) × ℕ)
    | [], _, nextId => ([], nextId)
    | c :: cs, rootId, nextId =>
      let (e1, n1) := RTree.edgesAux c nextId (nextId + 1)
      let (e2, n2) := RTree.edgesList cs rootId n1
      ((rootId, nextId) :: (e1 ++ e2), n2)
end

private def RTree.edges (t : RTree) : List (ℕ × ℕ) := (RTree.edgesAux t 0 1).1

private lemma RTree.edgesAux_snd_eq (t : RTree) (r n : ℕ) :
    (RTree.edgesAux t r n).2 = n + t.size - 1 := by
  refine @RTree.rec
    (motive_1 := fun t => ∀ r n, (RTree.edgesAux t r n).2 = n + t.size - 1)
    (motive_2 := fun cs => ∀ r n, (RTree.edgesList cs r n).2 = n + RTree.sizeList cs)
    (fun cs ih r n => by
      simp only [RTree.edgesAux, RTree.size]
      have := ih r n
      omega)
    (fun _ _ => by simp [RTree.edgesList, RTree.sizeList])
    (fun c cs ihc ihcs r n => by
      simp only [RTree.edgesList, RTree.sizeList]
      have h1 := ihc n (n + 1)
      have h2 := ihcs r (RTree.edgesAux c n (n + 1)).2
      have hpos := c.size_pos
      omega)
    t r n

private def genForest (table : List (List (RTree × ℕ))) : ℕ → ℕ → ℕ → List (List RTree)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, budget + 1, minCode =>
    (List.range (budget + 1)).flatMap fun i =>
      let s := i + 1
      (table.getD s []).flatMap fun p =>
        if minCode ≤ p.2 then
          (genForest table fuel (budget + 1 - s) p.2).map (p.1 :: ·)
        else []

private def genCanonTable : ℕ → List (List (RTree × ℕ))
  | 0 => [[]]
  | k + 1 =>
    let prev := genCanonTable k
    let cur := (genForest prev k k 0).map fun cs =>
      let t := RTree.node cs
      (t, t.code)
    prev ++ [cur]

private def genCanonTrees (k : ℕ) : List RTree :=
  ((genCanonTable k).getD k []).map Prod.fst

private lemma genCanonTable_length (k : ℕ) : (genCanonTable k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [genCanonTable, List.length_append, ih]

private lemma genCanonTable_getD_of_le {k m : ℕ} (h : m ≤ k) :
    (genCanonTable k).getD m [] = (genCanonTable m).getD m [] := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hm : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hlen : m < (genCanonTable k).length := by
        rw [genCanonTable_length]
        omega
      simp only [genCanonTable, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlen]
      simpa [List.getD_eq_getElem?_getD] using ih hm

private lemma mem_genForest {table : List (List (RTree × ℕ))} {k : ℕ}
    (hspec : ∀ s, 1 ≤ s → s ≤ k → ∀ c : RTree, c.IsCanon → c.size = s → (c, c.code) ∈ table.getD s []) :
    ∀ (cs : List RTree) (fuel budget minCode : ℕ),
      RTree.sizeList cs = budget → budget ≤ fuel → budget ≤ k →
      RTree.IsCanonList cs →
      List.Pairwise (fun a b => a.code ≤ b.code) cs →
      (∀ c ∈ cs, minCode ≤ c.code) →
      cs ∈ genForest table fuel budget minCode := by
  intro cs
  induction cs with
  | nil =>
    intro fuel budget minCode hsz _ _ _ _ _
    have hb : budget = 0 := by simpa [RTree.sizeList] using hsz.symm
    subst hb
    cases fuel <;> simp [genForest]
  | cons c rs ih =>
    intro fuel budget minCode hsz hfl hbk hcan hpw hmin
    have hc_pos : 1 ≤ c.size := c.size_pos
    have hsz' : c.size + RTree.sizeList rs = budget := by simpa [RTree.sizeList] using hsz
    have hb_pos : 1 ≤ budget := by omega
    have hf_pos : 1 ≤ fuel := by omega
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : budget ≠ 0)
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [genForest, List.mem_flatMap, List.mem_range]
    refine ⟨c.size - 1, by omega, ?_⟩
    have hs1 : c.size - 1 + 1 = c.size := by omega
    rw [hs1]
    refine ⟨(c, c.code), hspec c.size hc_pos (by omega) c hcan.1 rfl, ?_⟩
    have hcm : minCode ≤ c.code := hmin c (by simp)
    simp only [hcm, ↓reduceIte]
    exact List.mem_map.mpr ⟨rs, ih f' (b' + 1 - c.size) c.code (by omega) (by omega) (by omega) hcan.2
      (List.Pairwise.of_cons hpw) (fun r hr => List.rel_of_pairwise_cons hpw hr), rfl⟩

private lemma genCanonTable_spec (k : ℕ) :
    ∀ s, 1 ≤ s → s ≤ k → ∀ c : RTree, c.IsCanon → c.size = s →
      (c, c.code) ∈ (genCanonTable k).getD s [] := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs1 hsk c hc hcsz
    cases k with
    | zero => omega
    | succ k' =>
      rcases eq_or_lt_of_le hsk with rfl | hlt
      · rcases c with ⟨cs⟩
        have hcsz' : RTree.sizeList cs = k' := by
          simp only [RTree.size] at hcsz
          omega
        have hmem_forest : cs ∈ genForest (genCanonTable k') k' k' 0 := by
          apply mem_genForest (k := k')
          · intro s' hs'1 hs'k c' hc' hsz'
            exact ih k' (Nat.lt_succ_self k') s' hs'1 hs'k c' hc' hsz'
          · exact hcsz'
          · exact le_refl k'
          · exact le_refl k'
          · exact hc.2
          · exact hc.1
          · intro _ _; exact Nat.zero_le _
        have hget : (genCanonTable (k' + 1)).getD (k' + 1) [] =
            (genForest (genCanonTable k') k' k' 0).map (fun cs => (RTree.node cs, (RTree.node cs).code)) := by
          simp only [genCanonTable, List.getD_eq_getElem?_getD]
          have hlen : (genCanonTable k').length = k' + 1 := genCanonTable_length k'
          rw [List.getElem?_append_right (by omega)]
          simp [hlen]
        rw [hget]
        exact List.mem_map.mpr ⟨cs, hmem_forest, rfl⟩
      · have hs_le : s ≤ k' := Nat.lt_succ_iff.mp hlt
        rw [genCanonTable_getD_of_le (m := s) (k := k' + 1) hsk]
        have hih := ih k' (Nat.lt_succ_self k') s hs1 hs_le c hc hcsz
        rwa [genCanonTable_getD_of_le (m := s) (k := k') hs_le] at hih

private lemma mem_genCanonTrees {k : ℕ} (hk : 1 ≤ k) {t : RTree}
    (ht : t.IsCanon) (hsz : t.size = k) : t ∈ genCanonTrees k := by
  dsimp [genCanonTrees]
  exact List.mem_map.mpr ⟨(t, t.code), genCanonTable_spec k k hk (le_refl k) t ht hsz, rfl⟩

/-! ## Part B. Converting a `SimpleGraph.IsTree` into a canonical `RTree` -/

private inductive LTree (V : Type*) where
  | node : V → List (LTree V) → LTree V

private def LTree.root {V : Type*} : LTree V → V
  | .node v _ => v

private def LTree.forget {V : Type*} : LTree V → RTree
  | .node _ cs => .node (cs.map LTree.forget)

private def LTree.verts {V : Type*} : LTree V → List V
  | .node v cs => v :: cs.flatMap LTree.verts

private lemma LTree.verts_length_eq_size {V : Type*} (t : LTree V) :
    t.verts.length = t.forget.size := by
  refine @LTree.rec V
    (motive_1 := fun t => t.verts.length = t.forget.size)
    (motive_2 := fun cs => (cs.flatMap LTree.verts).length = RTree.sizeList (cs.map LTree.forget))
    (fun v cs ih => by
      simp only [LTree.verts, LTree.forget, RTree.size, List.length_cons]
      omega)
    (by simp [RTree.sizeList])
    (fun c cs ihc ihcs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, RTree.sizeList]
      omega)
    t

private def LTree.adjPairs {V : Type*} : LTree V → List (V × V)
  | .node v cs => cs.flatMap (fun c => (v, c.root) :: c.adjPairs)

private lemma RTree.edgesAux_getD_adj {V : Type*} (t : LTree V) :
    ∀ (L : List V) (r off : ℕ) (v₀ : V),
      r < L.length → off + (t.verts.length - 1) ≤ L.length →
      L.getD r v₀ = t.root →
      (∀ i < t.verts.length - 1, L.getD (off + i) v₀ = t.verts.getD (i + 1) v₀) →
      ∀ e ∈ (RTree.edgesAux t.forget r off).1,
        e.1 < L.length ∧ e.2 < L.length ∧ (L.getD e.1 v₀, L.getD e.2 v₀) ∈ t.adjPairs := by
  refine @LTree.rec V
    (motive_1 := fun t => ∀ (L : List V) (r off : ℕ) (v₀ : V),
      r < L.length → off + (t.verts.length - 1) ≤ L.length →
      L.getD r v₀ = t.root →
      (∀ i < t.verts.length - 1, L.getD (off + i) v₀ = t.verts.getD (i + 1) v₀) →
      ∀ e ∈ (RTree.edgesAux t.forget r off).1,
        e.1 < L.length ∧ e.2 < L.length ∧ (L.getD e.1 v₀, L.getD e.2 v₀) ∈ t.adjPairs)
    (motive_2 := fun cs => ∀ (L : List V) (r off : ℕ) (v₀ : V),
      r < L.length → off + (cs.flatMap LTree.verts).length ≤ L.length →
      (∀ i < (cs.flatMap LTree.verts).length,
        L.getD (off + i) v₀ = (cs.flatMap LTree.verts).getD i v₀) →
      ∀ e ∈ (RTree.edgesList (cs.map LTree.forget) r off).1,
        e.1 < L.length ∧ e.2 < L.length ∧
          (L.getD e.1 v₀, L.getD e.2 v₀) ∈ cs.flatMap (fun c => (L.getD r v₀, c.root) :: c.adjPairs))
    (fun v cs ih L r off v₀ hr hoff hroot hslice e he => by
      simp only [LTree.forget, RTree.edgesAux] at he
      simp only [LTree.verts, List.length_cons, Nat.add_sub_cancel] at hoff hslice
      have hroot' : L.getD r v₀ = v := hroot
      have hsub := ih L r off v₀ hr hoff (fun i hi => by
        simpa [LTree.verts, List.getD_eq_getElem?_getD] using hslice i hi) e he
      rw [hroot'] at hsub
      simpa [LTree.adjPairs] using hsub)
    (fun _ _ _ _ _ _ _ _ he => by simp [RTree.edgesList] at he)
    (fun c cs ihc ihcs L r off v₀ hr hoff hslice e he => by
      simp only [List.map_cons, RTree.edgesList, List.mem_cons, List.mem_append] at he
      have hc_len : 1 ≤ c.verts.length := by cases c; simp [LTree.verts]
      have htot : c.verts.length + (cs.flatMap LTree.verts).length =
          ((c :: cs).flatMap LTree.verts).length := by simp [List.flatMap_cons]
      have hc_root : L.getD off v₀ = c.root := by
        have h0 := hslice 0 (by omega)
        rcases c with ⟨w, ccs⟩
        simpa [LTree.verts, LTree.root] using h0
      have h_next : (RTree.edgesAux c.forget off (off + 1)).2 = off + c.verts.length := by
        rw [RTree.edgesAux_snd_eq, ← LTree.verts_length_eq_size]
        omega
      rcases he with rfl | he1 | he2
      · refine ⟨hr, by omega, ?_⟩
        rw [hc_root]
        simp [List.mem_flatMap]
      · have h1 := ihc L off (off + 1) v₀ (by omega) (by omega) hc_root (fun i hi => by
          have hs := hslice (i + 1) (by omega)
          rcases c with ⟨w, ccs⟩
          simp only [LTree.verts, List.flatMap_cons, List.length_cons, Nat.add_sub_cancel,
            List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ] at hi hs ⊢
          rw [show off + (i + 1) = off + 1 + i by omega] at hs
          rw [hs, List.getElem?_append_left hi]) e he1
        refine ⟨h1.1, h1.2.1, List.mem_flatMap.mpr ⟨c, by simp, List.mem_cons_of_mem _ h1.2.2⟩⟩
      · rw [h_next] at he2
        have h2 := ihcs L r (off + c.verts.length) v₀ hr (by omega) (fun i hi => by
          have hs := hslice (c.verts.length + i) (by omega)
          have hadd : off + c.verts.length + i = off + (c.verts.length + i) := by omega
          rw [hadd, hs]
          simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_add_right c.verts.length i)]
          simp) e he2
        exact ⟨h2.1, h2.2.1, by
          rcases List.mem_flatMap.mp h2.2.2 with ⟨c', hc', hmem'⟩
          exact List.mem_flatMap.mpr ⟨c', by simp [hc'], hmem'⟩⟩)
    t

private lemma RTree.edges_getD_adj {V : Type*} (t : LTree V) (v₀ : V) :
    ∀ e ∈ t.forget.edges,
      e.1 < t.verts.length ∧ e.2 < t.verts.length ∧
      (t.verts.getD e.1 v₀, t.verts.getD e.2 v₀) ∈ t.adjPairs := by
  have hlen : 1 ≤ t.verts.length := by cases t; simp [LTree.verts]
  refine RTree.edgesAux_getD_adj t t.verts 0 1 v₀ hlen (by omega)
    (by cases t; simp [LTree.verts, LTree.root]) (fun i _ => by
      rw [Nat.add_comm])

open Classical in
private noncomputable def buildLTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (depth : V → ℕ) : ℕ → V → LTree V
  | 0, v => .node v []
  | fuel + 1, v =>
    let ch := (Finset.univ.filter fun w => T.Adj v w ∧ depth w = depth v + 1).toList
    .node v (ch.map (buildLTree T depth fuel))

private lemma buildLTree_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (depth : V → ℕ) (fuel : ℕ) (v : V) :
    (buildLTree T depth fuel v).root = v := by
  cases fuel <;> rfl

private lemma buildLTree_adjPairs {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (depth : V → ℕ) :
    ∀ fuel v, ∀ e ∈ (buildLTree T depth fuel v).adjPairs, T.Adj e.1 e.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v e he
    simp [buildLTree, LTree.adjPairs] at he
  | succ fuel ih =>
    intro v e he
    classical
    simp only [buildLTree, LTree.adjPairs, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨c, ⟨w, hw, rfl⟩, he'⟩
    rw [buildLTree_root] at he'
    rcases List.mem_cons.mp he' with rfl | he''
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2.1
    · exact ih w e he''

private def sortLTree {V : Type*} : LTree V → LTree V
  | .node v cs =>
    let cs' := (cs.map sortLTree).mergeSort (fun a b => decide (a.forget.code ≤ b.forget.code))
    .node v cs'

private lemma sortLTree_root {V : Type*} (t : LTree V) : (sortLTree t).root = t.root := by
  cases t; simp [sortLTree, LTree.root]

private lemma sortLTree_isCanon {V : Type*} (t : LTree V) : (sortLTree t).forget.IsCanon := by
  refine @LTree.rec V
    (motive_1 := fun t => (sortLTree t).forget.IsCanon)
    (motive_2 := fun cs => ∀ x ∈ cs, (sortLTree x).forget.IsCanon)
    (fun v cs ih => by
      simp only [sortLTree, LTree.forget, RTree.IsCanon]
      let mapped := cs.map sortLTree
      let sorted := mapped.mergeSort (fun a b => decide (a.forget.code ≤ b.forget.code))
      refine ⟨?_, isCanonList_of_forall _ fun c hc => ?_⟩
      · have hpw : List.Pairwise (fun a b => decide (a.forget.code ≤ b.forget.code) = true) sorted :=
          List.pairwise_mergeSort
            (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
            (fun a b => by
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              exact le_total _ _)
            mapped
        rw [List.pairwise_map]
        exact hpw.imp (fun h => of_decide_eq_true h)
      · rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        have hx' : x ∈ mapped := (List.mergeSort_perm _ _).mem_iff.mp hx
        rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
        exact ih y hy)
    (fun _ hx => by cases hx)
    (fun c cs ihc ihcs x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihc
      · exact ihcs x hx)
    t

private lemma list_flatMap_perm {α β : Type*} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => simpa [List.flatMap_cons] using List.Perm.append_left (f a) ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma sortLTree_perm_verts {V : Type*} (t : LTree V) :
    (sortLTree t).verts.Perm t.verts := by
  refine @LTree.rec V
    (motive_1 := fun t => (sortLTree t).verts.Perm t.verts)
    (motive_2 := fun cs => (cs.map sortLTree).flatMap LTree.verts |>.Perm (cs.flatMap LTree.verts))
    (fun v cs ih => by
      simp only [sortLTree, LTree.verts]
      refine List.Perm.cons v ?_
      have hpm : ((cs.map sortLTree).mergeSort
          (fun a b => decide (a.forget.code ≤ b.forget.code))).Perm (cs.map sortLTree) :=
        List.mergeSort_perm _ _
      exact (list_flatMap_perm LTree.verts hpm).trans ih)
    List.Perm.nil
    (fun c cs ihc ihcs => by
      simp only [List.map_cons, List.flatMap_cons]
      exact ihc.append ihcs)
    t

private lemma sortLTree_adjPairs_sub {V : Type*} (t : LTree V) :
    ∀ e ∈ (sortLTree t).adjPairs, e ∈ t.adjPairs := by
  refine @LTree.rec V
    (motive_1 := fun t => ∀ e ∈ (sortLTree t).adjPairs, e ∈ t.adjPairs)
    (motive_2 := fun cs => ∀ x ∈ cs, ∀ e ∈ (sortLTree x).adjPairs, e ∈ x.adjPairs)
    (fun v cs ih e he => by
      simp only [sortLTree, LTree.adjPairs, List.mem_flatMap] at he ⊢
      rcases he with ⟨c, hc, hec⟩
      have hc' : c ∈ cs.map sortLTree := (List.mergeSort_perm _ _).mem_iff.mp hc
      rcases List.mem_map.mp hc' with ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [sortLTree_root] at hec
      rcases List.mem_cons.mp hec with rfl | hec'
      · simp
      · exact List.mem_cons_of_mem _ (ih x hx e hec'))
    (fun _ hx => by cases hx)
    (fun c cs ihc ihcs x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihc
      · exact ihcs x hx)
    t

private lemma takeUntil_length_inj {V : Type*} [DecidableEq V] {T : SimpleGraph V} :
    ∀ {a b : V} (q : T.Walk a b), q.IsPath → ∀ {x y : V}
      (hx : x ∈ q.support) (hy : y ∈ q.support),
      (q.takeUntil x hx).length = (q.takeUntil y hy).length → x = y := by
  intro a b q
  induction q with
  | nil =>
    intro _ x y hx hy _
    simp at hx hy
    exact hx.trans hy.symm
  | @cons a c b hadj q' ih =>
    intro hq x y hx hy hlen
    by_cases hxa : x = a
    · subst hxa
      have hx0 : ((SimpleGraph.Walk.cons hadj q').takeUntil x hx).length = 0 := by
        rw [SimpleGraph.Walk.takeUntil_first]
        rfl
      rw [hx0] at hlen
      by_cases hya : y = x
      · exact hya.symm
      · have hy' : y ∈ q'.support := by
          simpa [SimpleGraph.Walk.support_cons, hya] using hy
        have hcons : (SimpleGraph.Walk.cons hadj q').takeUntil y hy =
            SimpleGraph.Walk.cons hadj (q'.takeUntil y hy') :=
          SimpleGraph.Walk.takeUntil_cons hy' (Ne.symm hya) hadj
        rw [hcons, SimpleGraph.Walk.length_cons] at hlen
        omega
    · by_cases hya : y = a
      · subst hya
        have hy0 : ((SimpleGraph.Walk.cons hadj q').takeUntil y hy).length = 0 := by
          rw [SimpleGraph.Walk.takeUntil_first]
          rfl
        have hx' : x ∈ q'.support := by
          simpa [SimpleGraph.Walk.support_cons, hxa] using hx
        have hcons : (SimpleGraph.Walk.cons hadj q').takeUntil x hx =
            SimpleGraph.Walk.cons hadj (q'.takeUntil x hx') :=
          SimpleGraph.Walk.takeUntil_cons hx' (Ne.symm hxa) hadj
        rw [hy0, hcons, SimpleGraph.Walk.length_cons] at hlen
        omega
      · have hx' : x ∈ q'.support := by
          simpa [SimpleGraph.Walk.support_cons, hxa] using hx
        have hy' : y ∈ q'.support := by
          simpa [SimpleGraph.Walk.support_cons, hya] using hy
        have hcons_x : (SimpleGraph.Walk.cons hadj q').takeUntil x hx =
            SimpleGraph.Walk.cons hadj (q'.takeUntil x hx') :=
          SimpleGraph.Walk.takeUntil_cons hx' (Ne.symm hxa) hadj
        have hcons_y : (SimpleGraph.Walk.cons hadj q').takeUntil y hy =
            SimpleGraph.Walk.cons hadj (q'.takeUntil y hy') :=
          SimpleGraph.Walk.takeUntil_cons hy' (Ne.symm hya) hadj
        rw [hcons_x, hcons_y, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons] at hlen
        exact ih hq.of_cons hx' hy' (by omega)

private lemma path_to_tree_lemmas {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (root₀ : V) :
    ∃ (p : ∀ v, T.Walk root₀ v),
      (∀ v, (p v).IsPath) ∧
      (∀ v (q : T.Walk root₀ v), q.IsPath → q = p v) := by
  choose p hp1 hp2 using fun v => hT.existsUnique_path root₀ v
  exact ⟨p, hp1, fun v q hq => hp2 v q hq⟩

open Classical in
private lemma nodup_verts_of_buildLTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (root₀ : V) :
    ∃ (lt : LTree V),
      lt.verts.Nodup ∧ (∀ w : V, w ∈ lt.verts) ∧ ∀ e ∈ lt.adjPairs, T.Adj e.1 e.2 := by
  obtain ⟨p, hp_path, hp_uniq⟩ := path_to_tree_lemmas hT root₀
  let depth : V → ℕ := fun v => (p v).length
  have hdepth_lt : ∀ v : V, depth v < Fintype.card V := fun v => by
    have hnd : (p v).support.Nodup := (hp_path v).support_nodup
    have hcard : (p v).support.length ≤ Fintype.card V := hnd.length_le_card
    have hlen : (p v).support.length = depth v + 1 := SimpleGraph.Walk.length_support _
    omega
  have htake : ∀ {u w : V} (hu : u ∈ (p w).support), (p w).takeUntil u hu = p u :=
    fun hu => hp_uniq _ _ ((hp_path _).takeUntil hu)
  have hdepth_adj : ∀ {u c : V}, T.Adj u c → depth c = depth u + 1 →
      ∀ {w : V}, c ∈ (p w).support → u ∈ (p w).support := by
    intro u c hadj hdep w hcw
    have hc_not : c ∉ (p u).support := by
      intro hcu
      have heq := htake hcu
      have hle : ((p u).takeUntil c hcu).length ≤ (p u).length :=
        SimpleGraph.Walk.length_takeUntil_le_length _ _
      rw [heq] at hle
      change depth c ≤ depth u at hle
      omega
    have hcrev : c ∉ (p u).reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hc_not
    have hqrev : (SimpleGraph.Walk.cons hadj.symm (p u).reverse).IsPath :=
      SimpleGraph.Walk.IsPath.cons (hp_path u).reverse hcrev
    have hpc : p c = (SimpleGraph.Walk.cons hadj.symm (p u).reverse).reverse :=
      (hp_uniq c _ hqrev.reverse).symm
    have huc : u ∈ (p c).support := by
      rw [hpc, SimpleGraph.Walk.support_reverse]
      simp [SimpleGraph.Walk.support_cons]
    have hspec := SimpleGraph.Walk.take_spec (p w) hcw
    rw [htake hcw] at hspec
    have hsupp := congrArg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append] at hsupp
    rw [← hsupp]
    exact List.mem_append.mpr (Or.inl huc)
  have hstep : ∀ {v w : V}, v ∈ (p w).support → v ≠ w →
      ∃ c : V, (T.Adj v c ∧ depth c = depth v + 1) ∧ c ∈ (p w).support := by
    intro v w hvw hvne
    let dr := (p w).dropUntil v hvw
    cases h_eq : dr with
    | nil => exact absurd rfl hvne
    | @cons _ c _ hadj q'' =>
      have hc_dr : c ∈ ((p w).dropUntil v hvw).support.tail := by
        change c ∈ dr.support.tail
        rw [h_eq]
        exact SimpleGraph.Walk.start_mem_support q''
      have hspec := SimpleGraph.Walk.take_spec (p w) hvw
      have hsupp := congrArg SimpleGraph.Walk.support hspec
      rw [SimpleGraph.Walk.support_append] at hsupp
      have hc_pw : c ∈ (p w).support := by
        rw [← hsupp]
        exact List.mem_append.mpr (Or.inr hc_dr)
      have hc_not_tk : c ∉ ((p w).takeUntil v hvw).support := by
        intro hc_tk
        have hnd := (hp_path w).support_nodup
        rw [← hsupp] at hnd
        exact (List.nodup_append.mp hnd).2.2 c hc_tk c hc_dr rfl
      have htk_rev : c ∉ ((p w).takeUntil v hvw).reverse.support := by
        simpa [SimpleGraph.Walk.support_reverse] using hc_not_tk
      have hq_path : (SimpleGraph.Walk.cons hadj.symm ((p w).takeUntil v hvw).reverse).IsPath :=
        SimpleGraph.Walk.IsPath.cons ((hp_path w).takeUntil hvw).reverse htk_rev
      have hpc := hp_uniq c _ hq_path.reverse
      have hlen_c : depth c = depth v + 1 := by
        dsimp [depth]
        rw [← hpc, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_reverse, htake hvw]
      exact ⟨c, ⟨hadj, hlen_c⟩, hc_pw⟩
  have hmain : ∀ fuel v, Fintype.card V - depth v ≤ fuel →
      (buildLTree T depth fuel v).verts.Nodup ∧
      ∀ w : V, w ∈ (buildLTree T depth fuel v).verts ↔ v ∈ (p w).support := by
    intro fuel
    induction fuel with
    | zero =>
      intro v hfv
      have := hdepth_lt v
      omega
    | succ fuel ih =>
      intro v hfv
      let ch := (Finset.univ.filter fun w => T.Adj v w ∧ depth w = depth v + 1).toList
      have hch_nd : ch.Nodup := Finset.nodup_toList _
      have hch_mem : ∀ c ∈ ch, T.Adj v c ∧ depth c = depth v + 1 := fun c hc =>
        (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
      have hch_iff : ∀ w c, c ∈ ch → (w ∈ (buildLTree T depth fuel c).verts ↔ c ∈ (p w).support) := by
        intro w c hc
        have hc_dep := (hch_mem c hc).2
        exact (ih c (by have := hdepth_lt c; omega)).2 w
      have hch_nd_v : ∀ c ∈ ch, (buildLTree T depth fuel c).verts.Nodup := fun c hc => by
        have hc_dep := (hch_mem c hc).2
        exact (ih c (by have := hdepth_lt c; omega)).1
      have h_iff : ∀ w : V, w ∈ (buildLTree T depth (fuel + 1) v).verts ↔ v ∈ (p w).support := by
        intro w
        simp only [buildLTree, LTree.verts, List.mem_cons, List.mem_flatMap, List.mem_map]
        constructor
        · rintro (rfl | ⟨t, ⟨c, hc, rfl⟩, hwt⟩)
          · exact SimpleGraph.Walk.end_mem_support _
          · have hcw := (hch_iff w c hc).mp hwt
            have hmc := hch_mem c hc
            exact hdepth_adj hmc.1 hmc.2 hcw
        · intro hvw
          by_cases heqv : w = v
          · exact Or.inl heqv
          · obtain ⟨c, hc_adj, hc_pw⟩ := hstep hvw (Ne.symm heqv)
            have hc_ch : c ∈ ch := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_adj⟩)
            exact Or.inr ⟨buildLTree T depth fuel c, ⟨c, hc_ch, rfl⟩, (hch_iff w c hc_ch).mpr hc_pw⟩
      refine ⟨?_, h_iff⟩
      simp only [buildLTree, LTree.verts]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨t, ⟨c, hc, rfl⟩, hvc⟩
        have hc_pw := (hch_iff v c hc).mp hvc
        have hlen := SimpleGraph.Walk.length_takeUntil_le_length (p v) hc_pw
        rw [htake hc_pw] at hlen
        have hdep := (hch_mem c hc).2
        change depth c ≤ depth v at hlen
        omega
      · rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro t ht
          rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩
          exact hch_nd_v c hc
        · rw [List.pairwise_map]
          exact hch_nd.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne => by
            dsimp only [Function.onFun]
            rw [List.disjoint_left]
            intro w hw1 hw2
            have h1 := (hch_iff w c₁ hc₁).mp hw1
            have h2 := (hch_iff w c₂ hc₂).mp hw2
            have hd1 : (p w).takeUntil c₁ h1 = p c₁ := htake h1
            have hd2 : (p w).takeUntil c₂ h2 = p c₂ := htake h2
            have heq_len : ((p w).takeUntil c₁ h1).length = ((p w).takeUntil c₂ h2).length := by
              rw [hd1, hd2]
              exact ((hch_mem c₁ hc₁).2).trans ((hch_mem c₂ hc₂).2).symm
            exact hne (takeUntil_length_inj (p w) (hp_path w) h1 h2 heq_len)
  refine ⟨buildLTree T depth (Fintype.card V) root₀, ?_, ?_, buildLTree_adjPairs T depth _ _⟩
  · exact (hmain (Fintype.card V) root₀ (by omega)).1
  · intro w
    exact ((hmain (Fintype.card V) root₀ (by omega)).2 w).mpr (SimpleGraph.Walk.start_mem_support _)

/-! ## Part C. Rosa's cyclic decomposition from a graceful labeling -/

private lemma mod_eq_ite {a m : ℕ} (ha : a < 2 * m) (_hm : 0 < m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private lemma graceful_implies_ringel {n : ℕ} (hn : 1 ≤ n)
    (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (g : Fin (n + 1) → Fin (n + 1)) (hg : Function.Injective g)
    (hdist : ∀ d : Fin n, ∃ u v : Fin (n + 1), T.Adj u v ∧ (g u).1 + (d.1 + 1) = (g v).1) :
    ∃ (decomp : Fin (2 * n + 1) → Finset (Sym2 (Fin (2 * n + 1)))),
      let KN : SimpleGraph (Fin (2 * n + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (n + 1) → Fin (2 * n + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (n + 1)), e ∈ T.edgeFinset → Sym2.map f e ∈ decomp i := by
  let diffEdge : Fin n → Sym2 (Fin (n + 1)) := fun d =>
    let u := Classical.choose (hdist d)
    let v := Classical.choose (Classical.choose_spec (hdist d))
    s(u, v)
  have hdiffEdge_spec : ∀ d : Fin n, diffEdge d ∈ T.edgeFinset ∧
      ∃ u v, diffEdge d = s(u, v) ∧ T.Adj u v ∧ (g u).1 + (d.1 + 1) = (g v).1 := by
    intro d
    let u := Classical.choose (hdist d)
    have hu := Classical.choose_spec (hdist d)
    let v := Classical.choose hu
    have hv := Classical.choose_spec hu
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hv.1, u, v, rfl, hv.1, hv.2⟩
  have hdiffEdge_inj : Function.Injective diffEdge := by
    intro d₁ d₂ heq
    obtain ⟨_, u₁, v₁, h1, _, hg1⟩ := hdiffEdge_spec d₁
    obtain ⟨_, u₂, v₂, h2, _, hg2⟩ := hdiffEdge_spec d₂
    have hs : s(u₁, v₁) = s(u₂, v₂) := h1.symm.trans (heq.trans h2)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext; omega
    · exfalso; omega
  have hsurj : ∀ e ∈ T.edgeFinset, ∃ d : Fin n, diffEdge d = e := by
    have hcard_T : T.edgeFinset.card = n := by
      have := hT.card_edgeFinset
      rw [Fintype.card_fin] at this
      omega
    have hcard_img : (Finset.univ.image diffEdge).card = n := by
      rw [Finset.card_image_of_injective _ hdiffEdge_inj, Finset.card_fin]
    have hsub : Finset.univ.image diffEdge ⊆ T.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨d, _, rfl⟩
      exact (hdiffEdge_spec d).1
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro e he
    rw [← heq_set, Finset.mem_image] at he
    rcases he with ⟨d, _, rfl⟩
    exact ⟨d, rfl⟩
  let m := 2 * n + 1
  have hm_pos : 0 < m := by omega
  let rot : Fin m → Fin (n + 1) → Fin m := fun i v =>
    ⟨((g v).1 + i.1) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_inj : ∀ i, Function.Injective (rot i) := by
    intro i u v heq
    have hv : ((g u).1 + i.1) % m = ((g v).1 + i.1) % m := congrArg Fin.val heq
    have hu_lt := (g u).2
    have hv_lt := (g v).2
    have hi_lt := i.2
    rw [mod_eq_ite (by omega) hm_pos, mod_eq_ite (by omega) hm_pos] at hv
    have hg_eq : (g u).1 = (g v).1 := by split_ifs at hv <;> omega
    exact hg (Fin.ext hg_eq)
  let decomp : Fin m → Finset (Sym2 (Fin m)) := fun i => T.edgeFinset.image (Sym2.map (rot i))
  refine ⟨decomp, ?_, ?_, ?_⟩
  · intro i e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
      rw [SimpleGraph.mem_edgeFinset]
      exact (hrot_inj i).ne hadj.ne
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := by
        simpa [SimpleGraph.mem_edgeFinset] using he
      have hxy_ne : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
      let k := (y.1 + m - x.1) % m
      have hk_eq : k = if y.1 + m - x.1 < m then y.1 + m - x.1 else y.1 + m - x.1 - m := by
        have hx := x.2; have hy := y.2
        exact mod_eq_ite (by omega) hm_pos
      have hk_range : 1 ≤ k ∧ k ≤ 2 * n := by
        have hx := x.2; have hy := y.2
        dsimp [m] at hk_eq ⊢
        split_ifs at hk_eq <;> omega
      by_cases hkn : k ≤ n
      · let d : Fin n := ⟨k - 1, by omega⟩
        obtain ⟨heT, u, v, heq_uv, hadj, huv⟩ := hdiffEdge_spec d
        let i : Fin m := ⟨(x.1 + m - (g u).1) % m, Nat.mod_lt _ hm_pos⟩
        have hi_eq : i.1 = if x.1 + m - (g u).1 < m then x.1 + m - (g u).1 else x.1 + m - (g u).1 - m := by
          have hx := x.2; have hgu := (g u).2
          exact mod_eq_ite (by omega) hm_pos
        have hrot_u : rot i u = x := Fin.ext (by
          have hx := x.2; have hgu := (g u).2
          dsimp [rot]
          rw [mod_eq_ite (by omega) hm_pos]
          split_ifs at hi_eq ⊢ <;> omega)
        have hrot_v : rot i v = y := Fin.ext (by
          have hx := x.2; have hy := y.2; have hgu := (g u).2; have hgv := (g v).2
          dsimp [rot, d] at *
          rw [mod_eq_ite (by omega) hm_pos]
          split_ifs at hi_eq hk_eq ⊢ <;> omega)
        refine ⟨i, Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp [hrot_u, hrot_v]⟩, ?_⟩
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨e₀, he₀, hmap⟩
        obtain ⟨d', hd'⟩ := hsurj e₀ he₀
        obtain ⟨_, u', v', heq', _, huv'⟩ := hdiffEdge_spec d'
        rw [← hd', heq'] at hmap
        rcases Sym2.eq_iff.mp (by simpa using hmap) with ⟨hxu, hyv⟩ | ⟨hyu, hxv⟩
        · have hx' : ((g u').1 + j.1) % m = x.1 := congrArg Fin.val hxu
          have hy' : ((g v').1 + j.1) % m = y.1 := congrArg Fin.val hyv
          have hgu' := (g u').2; have hgv' := (g v').2; have hj_lt := j.2; have hx_lt := x.2; have hy_lt := y.2
          rw [mod_eq_ite (by omega) hm_pos] at hx' hy'
          have hdk : d'.1 + 1 = k := by
            dsimp [m] at hx' hy' hk_eq ⊢
            split_ifs at hx' hy' hk_eq <;> omega
          have hdd' : d' = d := Fin.ext (by dsimp [d]; omega)
          have hpair : s(u', v') = s(u, v) := heq'.symm.trans ((congrArg diffEdge hdd').trans heq_uv)
          have huu' : u' = u := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exfalso; omega
          subst huu'
          ext
          dsimp [m] at hx' hi_eq ⊢
          split_ifs at hx' hi_eq <;> omega
        · exfalso
          have hx' : ((g v').1 + j.1) % m = x.1 := congrArg Fin.val hxv
          have hy' : ((g u').1 + j.1) % m = y.1 := congrArg Fin.val hyu
          have hgu' := (g u').2; have hgv' := (g v').2; have hj_lt := j.2; have hx_lt := x.2; have hy_lt := y.2
          rw [mod_eq_ite (by omega) hm_pos] at hx' hy'
          dsimp [m] at hx' hy' hk_eq ⊢
          split_ifs at hx' hy' hk_eq <;> omega
      · let k' := (x.1 + m - y.1) % m
        have hk'_eq : k' = if x.1 + m - y.1 < m then x.1 + m - y.1 else x.1 + m - y.1 - m := by
          have hx := x.2; have hy := y.2
          exact mod_eq_ite (by omega) hm_pos
        have hk'_range : 1 ≤ k' ∧ k' ≤ n := by
          have hx := x.2; have hy := y.2
          dsimp [m] at hk_eq hk'_eq ⊢
          split_ifs at hk_eq hk'_eq <;> omega
        let d : Fin n := ⟨k' - 1, by omega⟩
        obtain ⟨heT, u, v, heq_uv, hadj, huv⟩ := hdiffEdge_spec d
        let i : Fin m := ⟨(y.1 + m - (g u).1) % m, Nat.mod_lt _ hm_pos⟩
        have hi_eq : i.1 = if y.1 + m - (g u).1 < m then y.1 + m - (g u).1 else y.1 + m - (g u).1 - m := by
          have hy := y.2; have hgu := (g u).2
          exact mod_eq_ite (by omega) hm_pos
        have hrot_u : rot i u = y := Fin.ext (by
          have hy := y.2; have hgu := (g u).2
          dsimp [rot]
          rw [mod_eq_ite (by omega) hm_pos]
          split_ifs at hi_eq ⊢ <;> omega)
        have hrot_v : rot i v = x := Fin.ext (by
          have hx := x.2; have hy := y.2; have hgu := (g u).2; have hgv := (g v).2
          dsimp [rot, d] at *
          rw [mod_eq_ite (by omega) hm_pos]
          split_ifs at hi_eq hk'_eq ⊢ <;> omega)
        refine ⟨i, Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp [hrot_u, hrot_v, Sym2.eq_swap]⟩, ?_⟩
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨e₀, he₀, hmap⟩
        obtain ⟨d', hd'⟩ := hsurj e₀ he₀
        obtain ⟨_, u', v', heq', _, huv'⟩ := hdiffEdge_spec d'
        rw [← hd', heq'] at hmap
        rcases Sym2.eq_iff.mp (by simpa using hmap) with ⟨hxu, hyv⟩ | ⟨hyu, hxv⟩
        · exfalso
          have hx' : ((g u').1 + j.1) % m = x.1 := congrArg Fin.val hxu
          have hy' : ((g v').1 + j.1) % m = y.1 := congrArg Fin.val hyv
          have hgu' := (g u').2; have hgv' := (g v').2; have hj_lt := j.2; have hx_lt := x.2; have hy_lt := y.2
          rw [mod_eq_ite (by omega) hm_pos] at hx' hy'
          dsimp [m] at hx' hy' hk_eq hk'_eq ⊢
          split_ifs at hx' hy' hk_eq hk'_eq <;> omega
        · have hx' : ((g v').1 + j.1) % m = x.1 := congrArg Fin.val hxv
          have hy' : ((g u').1 + j.1) % m = y.1 := congrArg Fin.val hyu
          have hgu' := (g u').2; have hgv' := (g v').2; have hj_lt := j.2; have hx_lt := x.2; have hy_lt := y.2
          rw [mod_eq_ite (by omega) hm_pos] at hx' hy'
          have hdk : d'.1 + 1 = k' := by
            dsimp [m] at hx' hy' hk'_eq ⊢
            split_ifs at hx' hy' hk'_eq <;> omega
          have hdd' : d' = d := Fin.ext (by dsimp [d]; omega)
          have hpair : s(u', v') = s(u, v) := heq'.symm.trans ((congrArg diffEdge hdd').trans heq_uv)
          have huu' : u' = u := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exfalso; omega
          subst huu'
          ext
          dsimp [m] at hy' hi_eq ⊢
          split_ifs at hy' hi_eq <;> omega
  · intro i
    exact ⟨rot i, hrot_inj i, fun e he => Finset.mem_image_of_mem _ he⟩

/-! ## Part D. Verified graceful labeling checker -/

private def checkGraceful (n : ℕ) (t : RTree) (lbl : List ℕ) : Bool :=
  lbl.length == n &&
  (List.range n).all (fun v => lbl.contains v) &&
  let es := t.edges
  (List.range (n - 1)).all (fun i =>
    let d := i + 1
    es.any (fun p =>
      let a := lbl.getD p.1 0
      let b := lbl.getD p.2 0
      (a + d == b) || (b + d == a)))

private lemma graceful_of_checkGraceful {n : ℕ}
    (T : SimpleGraph (Fin (n + 1)))
    (lt : LTree (Fin (n + 1))) (hlt_nd : lt.verts.Nodup) (hlt_all : ∀ w, w ∈ lt.verts)
    (hlt_adj : ∀ e ∈ lt.adjPairs, T.Adj e.1 e.2)
    (lbl : List ℕ) (hchk : checkGraceful (n + 1) lt.forget lbl = true) :
    ∃ g : Fin (n + 1) → Fin (n + 1), Function.Injective g ∧
      ∀ d : Fin n, ∃ u v : Fin (n + 1), T.Adj u v ∧ (g u).1 + (d.1 + 1) = (g v).1 := by
  simp only [checkGraceful, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true, Prod.exists, Nat.add_sub_cancel] at hchk
  rcases hchk with ⟨⟨hlen_lbl, hrange⟩, hdiffs⟩
  have hlt_len : lt.verts.length = n + 1 := by
    have h1 : lt.verts.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w =>
      List.mem_toFinset.mpr (hlt_all w)
    have h2 := List.toFinset_card_of_nodup hlt_nd
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  let φ : Fin (n + 1) → Fin (n + 1) := fun x =>
    ⟨lbl.idxOf x.1, by
      have hm : x.1 ∈ lbl := List.contains_iff_mem.mp (hrange x.1 x.2)
      have hl := List.idxOf_lt_length_iff.mpr hm
      omega⟩
  have hφ_inj : Function.Injective φ := fun x y h => by
    have heq_idx : lbl.idxOf x.1 = lbl.idxOf y.1 := congrArg Fin.val h
    have hx_len : lbl.idxOf x.1 < lbl.length :=
      List.idxOf_lt_length_iff.mpr (List.contains_iff_mem.mp (hrange x.1 x.2))
    have hy_len : lbl.idxOf y.1 < lbl.length :=
      List.idxOf_lt_length_iff.mpr (List.contains_iff_mem.mp (hrange y.1 y.2))
    have hx_val : lbl[lbl.idxOf x.1] = x.1 := List.getElem_idxOf hx_len
    have hy_val : lbl[lbl.idxOf y.1] = y.1 := List.getElem_idxOf hy_len
    ext
    calc
      x.1 = lbl[lbl.idxOf x.1] := hx_val.symm
      _ = lbl[lbl.idxOf y.1] := by simp only [heq_idx]
      _ = y.1 := hy_val
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  have h_lbl_spec : ∀ (j : ℕ) (hj : j < n + 1), ∃ x : Fin (n + 1), lbl.getD j 0 = x.1 ∧ φ x = ⟨j, hj⟩ := by
    intro j hj
    obtain ⟨x, hx⟩ := hφ_surj ⟨j, hj⟩
    have hj_idx : lbl.idxOf x.1 = j := congrArg Fin.val hx
    have hx_len : lbl.idxOf x.1 < lbl.length :=
      List.idxOf_lt_length_iff.mpr (List.contains_iff_mem.mp (hrange x.1 x.2))
    have hget : lbl.getD j 0 = x.1 := by
      simp only [List.getD_eq_getElem?_getD, ← hj_idx, List.getElem?_eq_getElem hx_len,
        Option.getD_some]
      exact List.getElem_idxOf hx_len
    exact ⟨x, hget, hx⟩
  have h_lbl_lt : ∀ j < n + 1, lbl.getD j 0 < n + 1 := fun j hj => by
    obtain ⟨x, hx_eq, _⟩ := h_lbl_spec j hj
    rw [hx_eq]; exact x.2
  have h_lbl_inj : ∀ j₁ j₂, j₁ < n + 1 → j₂ < n + 1 →
      lbl.getD j₁ 0 = lbl.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    obtain ⟨x₁, h1, hp1⟩ := h_lbl_spec j₁ hj₁
    obtain ⟨x₂, h2, hp2⟩ := h_lbl_spec j₂ hj₂
    have hx : x₁ = x₂ := Fin.ext (h1.symm.trans (heq.trans h2))
    subst hx
    exact congrArg Fin.val (hp1.symm.trans hp2)
  let g : Fin (n + 1) → Fin (n + 1) := fun v =>
    let idx := lt.verts.idxOf v
    ⟨lbl.getD idx 0, h_lbl_lt idx ((List.idxOf_lt_length_iff.mpr (hlt_all v)).trans_eq hlt_len)⟩
  have hg_inj : Function.Injective g := fun u v heq => by
    have hiu : lt.verts.idxOf u < n + 1 := (List.idxOf_lt_length_iff.mpr (hlt_all u)).trans_eq hlt_len
    have hiv : lt.verts.idxOf v < n + 1 := (List.idxOf_lt_length_iff.mpr (hlt_all v)).trans_eq hlt_len
    have hi_eq : lt.verts.idxOf u = lt.verts.idxOf v :=
      h_lbl_inj _ _ hiu hiv (congrArg Fin.val heq)
    have hgu : lt.verts[lt.verts.idxOf u]'(hiu.trans_eq hlt_len.symm) = u := List.getElem_idxOf _
    have hgv : lt.verts[lt.verts.idxOf v]'(hiv.trans_eq hlt_len.symm) = v := List.getElem_idxOf _
    calc
      u = lt.verts[lt.verts.idxOf u] := hgu.symm
      _ = lt.verts[lt.verts.idxOf v] := by simp only [hi_eq]
      _ = v := hgv
  refine ⟨g, hg_inj, fun d => ?_⟩
  obtain ⟨p₁, p₂, hp_mem, hp_diff⟩ := hdiffs d.1 d.2
  obtain ⟨hp1_lt, hp2_lt, hp_adj⟩ := RTree.edges_getD_adj lt 0 (p₁, p₂) hp_mem
  have hadj_T : T.Adj (lt.verts.getD p₁ 0) (lt.verts.getD p₂ 0) := hlt_adj _ hp_adj
  let u := lt.verts.getD p₁ 0
  let v := lt.verts.getD p₂ 0
  have hu_idx : lt.verts.idxOf u = p₁ := by
    have hnd := List.nodup_iff_injective_getElem.mp hlt_nd
    have hu_len : lt.verts.idxOf u < lt.verts.length := List.idxOf_lt_length_iff.mpr (hlt_all u)
    have hp1' : p₁ < lt.verts.length := hp1_lt
    have h1 : lt.verts[lt.verts.idxOf u] = u := List.getElem_idxOf hu_len
    have h2 : lt.verts[p₁] = u := by
      simp only [u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1', Option.getD_some]
    exact congrArg Fin.val (@hnd ⟨lt.verts.idxOf u, hu_len⟩ ⟨p₁, hp1'⟩ (h1.trans h2.symm))
  have hv_idx : lt.verts.idxOf v = p₂ := by
    have hnd := List.nodup_iff_injective_getElem.mp hlt_nd
    have hv_len : lt.verts.idxOf v < lt.verts.length := List.idxOf_lt_length_iff.mpr (hlt_all v)
    have hp2' : p₂ < lt.verts.length := hp2_lt
    have h1 : lt.verts[lt.verts.idxOf v] = v := List.getElem_idxOf hv_len
    have h2 : lt.verts[p₂] = v := by
      simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2', Option.getD_some]
    exact congrArg Fin.val (@hnd ⟨lt.verts.idxOf v, hv_len⟩ ⟨p₂, hp2'⟩ (h1.trans h2.symm))
  have hgu : (g u).1 = lbl.getD p₁ 0 := by simp [g, hu_idx]
  have hgv : (g v).1 = lbl.getD p₂ 0 := by simp [g, hv_idx]
  rcases hp_diff with h_ab | h_ba
  · exact ⟨u, v, hadj_T, by rw [hgu, hgv]; exact h_ab⟩
  · exact ⟨v, u, hadj_T.symm, by rw [hgu, hgv]; exact h_ba⟩

private lemma list_getElem_mem_zip {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β} {i : ℕ} (h1 : i < l₁.length) (h2 : i < l₂.length),
      (l₁[i], l₂[i]) ∈ l₁.zip l₂
  | _ :: _, _ :: _, 0, _, _ => by simp
  | _ :: l₁, _ :: l₂, i + 1, h1, h2 => by
    simp only [List.zip_cons_cons, List.mem_cons, List.getElem_cons_succ]
    exact Or.inr (list_getElem_mem_zip (Nat.succ_lt_succ_iff.mp h1) (Nat.succ_lt_succ_iff.mp h2))

private def table9 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7, 8, 4], [0, 1, 2, 4, 6, 7, 8, 3, 5], [0, 1, 3, 5, 6, 7, 8, 4, 2], [0, 1, 2, 5, 7, 6, 3, 8, 4], [0, 1, 2, 6, 7, 8, 3, 4, 5], [0, 1, 3, 5, 7, 8, 2, 4, 6], [0, 1, 3, 5, 7, 8, 2, 4, 6], [0, 1, 3, 5, 7, 8, 2, 6, 4], [0, 1, 3, 6, 8, 4, 7, 2, 5], [0, 1, 4, 6, 7, 2, 8, 5, 3], [4, 1, 2, 3, 0, 5, 6, 7, 8], [0, 1, 4, 7, 8, 3, 6, 2, 5], [0, 1, 4, 7, 8, 2, 3, 5, 6], [0, 1, 5, 7, 8, 2, 4, 6, 3], [0, 2, 5, 6, 8, 1, 4, 7, 3], [0, 3, 5, 7, 8, 2, 1, 4, 6], [0, 1, 5, 7, 8, 2, 4, 6, 3], [0, 1, 5, 7, 8, 2, 6, 3, 4], [0, 2, 4, 5, 8, 1, 7, 6, 3], [0, 1, 6, 3, 5, 7, 2, 8, 4], [0, 1, 7, 4, 6, 8, 2, 3, 5], [0, 1, 4, 7, 5, 8, 2, 3, 6], [0, 1, 7, 8, 3, 6, 2, 4, 5], [0, 1, 5, 8, 2, 7, 3, 6, 4], [0, 1, 5, 7, 3, 4, 8, 2, 6], [0, 1, 6, 7, 5, 2, 8, 3, 4], [0, 1, 5, 7, 3, 6, 8, 2, 4], [3, 1, 2, 0, 4, 5, 6, 7, 8], [1, 4, 5, 0, 2, 6, 7, 8, 3], [1, 3, 6, 0, 4, 7, 8, 2, 5], [1, 5, 6, 0, 3, 7, 8, 2, 4], [2, 5, 7, 0, 6, 4, 3, 8, 1], [1, 2, 4, 5, 3, 0, 6, 7, 8], [0, 1, 7, 8, 3, 2, 5, 6, 4], [0, 3, 4, 8, 1, 2, 7, 5, 6], [0, 2, 5, 8, 4, 1, 7, 6, 3], [0, 2, 3, 8, 4, 5, 1, 6, 7], [0, 2, 4, 8, 1, 7, 3, 6, 5], [1, 2, 3, 4, 0, 5, 6, 7, 8], [1, 4, 5, 2, 0, 6, 7, 8, 3], [0, 2, 4, 8, 1, 7, 6, 3, 5], [0, 2, 8, 7, 1, 5, 6, 3, 4], [0, 2, 8, 7, 1, 5, 4, 6, 3], [4, 2, 3, 1, 5, 0, 6, 7, 8], [0, 3, 4, 8, 1, 7, 2, 5, 6], [0, 2, 5, 8, 1, 7, 3, 4, 6], [0, 3, 5, 8, 1, 7, 6, 2, 4], [0, 1, 6, 2, 8, 3, 7, 4, 5], [0, 1, 5, 3, 7, 4, 8, 2, 6], [4, 1, 2, 3, 0, 5, 6, 7, 8], [1, 5, 6, 4, 0, 3, 7, 8, 2], [0, 2, 4, 3, 8, 5, 1, 6, 7], [0, 2, 6, 5, 8, 1, 3, 7, 4], [0, 1, 7, 4, 8, 2, 6, 3, 5], [1, 4, 3, 2, 5, 0, 6, 7, 8], [0, 2, 4, 5, 8, 1, 7, 6, 3], [0, 2, 5, 6, 8, 1, 7, 3, 4], [0, 2, 5, 4, 8, 1, 7, 3, 6], [5, 1, 2, 3, 4, 0, 6, 7, 8], [0, 1, 7, 4, 5, 8, 3, 2, 6], [0, 3, 4, 2, 5, 8, 1, 6, 7], [0, 3, 4, 5, 6, 8, 1, 7, 2], [5, 1, 2, 4, 3, 0, 6, 7, 8], [0, 2, 5, 6, 3, 8, 4, 1, 7], [0, 2, 7, 1, 5, 8, 3, 4, 6], [0, 2, 8, 3, 6, 7, 1, 5, 4], [2, 1, 0, 3, 4, 5, 6, 7, 8], [1, 4, 0, 2, 5, 6, 8, 7, 3], [2, 5, 0, 1, 6, 7, 8, 3, 4], [1, 5, 0, 3, 6, 8, 7, 2, 4], [1, 5, 0, 2, 6, 7, 4, 8, 3], [1, 4, 0, 6, 8, 7, 2, 3, 5], [1, 6, 0, 4, 7, 8, 2, 5, 3], [2, 3, 0, 7, 8, 6, 1, 4, 5], [1, 6, 0, 4, 7, 8, 2, 5, 3], [1, 6, 0, 3, 7, 5, 8, 2, 4], [1, 3, 0, 5, 7, 4, 8, 2, 6], [2, 3, 4, 1, 0, 5, 6, 7, 8], [6, 4, 1, 5, 0, 3, 7, 8, 2], [2, 3, 0, 4, 8, 5, 1, 6, 7], [1, 5, 0, 7, 8, 2, 3, 6, 4], [1, 4, 0, 7, 8, 2, 6, 3, 5], [3, 2, 1, 4, 5, 0, 6, 7, 8], [2, 6, 0, 5, 8, 1, 7, 4, 3], [3, 5, 0, 4, 8, 1, 7, 2, 6], [2, 6, 0, 5, 8, 1, 7, 4, 3], [1, 4, 0, 6, 2, 7, 5, 8, 3], [1, 4, 5, 3, 2, 0, 6, 7, 8], [1, 4, 0, 7, 5, 8, 3, 2, 6], [1, 6, 0, 7, 3, 8, 2, 4, 5], [2, 7, 0, 6, 3, 8, 1, 5, 4], [2, 7, 0, 6, 3, 5, 8, 1, 4], [1, 5, 0, 7, 4, 6, 8, 2, 3], [2, 7, 0, 6, 3, 4, 8, 1, 5], [1, 2, 3, 0, 4, 5, 6, 7, 8], [3, 6, 1, 0, 4, 5, 7, 8, 2], [3, 6, 1, 0, 5, 7, 8, 2, 4], [3, 6, 2, 0, 4, 5, 8, 1, 7], [6, 3, 1, 0, 4, 7, 5, 8, 2], [3, 4, 1, 5, 2, 0, 6, 7, 8], [5, 6, 2, 0, 4, 8, 3, 1, 7], [2, 4, 3, 0, 8, 7, 1, 5, 6], [7, 3, 2, 0, 6, 8, 1, 4, 5], [6, 4, 1, 0, 7, 3, 8, 2, 5], [6, 4, 1, 0, 7, 3, 8, 2, 5], [3, 2, 1, 4, 0, 5, 6, 7, 8], [3, 5, 6, 1, 0, 4, 7, 8, 2], [3, 5, 6, 1, 0, 7, 8, 2, 4], [3, 4, 6, 2, 0, 5, 8, 1, 7], [2, 4, 7, 3, 0, 6, 5, 8, 1], [2, 3, 4, 1, 5, 0, 6, 7, 8], [4, 5, 2, 7, 3, 0, 6, 8, 1], [4, 3, 2, 5, 1, 6, 0, 7, 8], [0, 3, 8, 1, 7, 2, 6, 4, 5], [0, 1, 4, 6, 2, 7, 5, 8, 3], [5, 1, 4, 3, 2, 0, 6, 7, 8], [0, 1, 4, 7, 5, 8, 3, 2, 6], [0, 1, 6, 7, 3, 8, 2, 4, 5], [0, 2, 7, 6, 3, 8, 1, 5, 4], [0, 2, 7, 6, 3, 5, 8, 1, 4], [0, 1, 5, 7, 4, 6, 8, 2, 3], [0, 2, 7, 6, 3, 4, 8, 1, 5], [3, 1, 2, 0, 4, 5, 6, 7, 8], [1, 3, 6, 0, 4, 5, 7, 8, 2], [1, 3, 6, 0, 5, 7, 8, 2, 4], [2, 3, 6, 0, 4, 5, 8, 1, 7], [1, 6, 3, 0, 4, 7, 5, 8, 2], [1, 3, 4, 5, 2, 0, 6, 7, 8], [2, 5, 6, 0, 4, 8, 3, 1, 7], [3, 2, 4, 0, 8, 7, 1, 5, 6], [2, 7, 3, 0, 6, 8, 1, 4, 5], [1, 6, 4, 0, 7, 3, 8, 2, 5], [1, 6, 4, 0, 7, 3, 8, 2, 5], [1, 3, 2, 4, 0, 5, 6, 7, 8], [6, 3, 5, 1, 0, 4, 7, 8, 2], [6, 3, 5, 1, 0, 7, 8, 2, 4], [6, 3, 4, 2, 0, 5, 8, 1, 7], [7, 2, 4, 3, 0, 6, 5, 8, 1], [4, 2, 3, 1, 5, 0, 6, 7, 8], [2, 4, 5, 7, 3, 0, 6, 8, 1], [2, 4, 3, 5, 1, 6, 0, 7, 8], [0, 5, 2, 8, 1, 7, 3, 4, 6], [4, 1, 2, 3, 0, 5, 6, 7, 8], [2, 1, 4, 5, 0, 6, 7, 8, 3], [6, 0, 7, 8, 1, 3, 5, 2, 4], [6, 0, 7, 8, 1, 4, 5, 3, 2], [6, 0, 7, 8, 1, 3, 4, 5, 2], [1, 4, 2, 3, 5, 0, 6, 7, 8], [6, 0, 7, 8, 1, 5, 2, 3, 4], [6, 0, 7, 8, 1, 5, 2, 3, 4], [6, 0, 7, 8, 1, 5, 2, 4, 3], [4, 1, 3, 2, 0, 5, 6, 7, 8], [1, 6, 3, 5, 0, 4, 7, 8, 2], [1, 6, 3, 5, 0, 7, 8, 2, 4], [2, 6, 3, 4, 0, 5, 8, 1, 7], [3, 7, 2, 4, 0, 6, 5, 8, 1], [1, 4, 2, 3, 5, 0, 6, 7, 8], [7, 2, 4, 5, 3, 0, 6, 8, 1], [5, 2, 4, 3, 1, 6, 0, 7, 8], [0, 3, 5, 4, 8, 1, 7, 2, 6], [5, 0, 6, 7, 8, 1, 2, 3, 4], [5, 1, 4, 3, 2, 0, 6, 7, 8], [2, 0, 6, 8, 1, 7, 3, 4, 5], [5, 1, 4, 2, 3, 0, 6, 7, 8], [1, 6, 0, 7, 8, 5, 2, 3, 4], [1, 6, 0, 7, 8, 5, 2, 3, 4], [5, 1, 4, 2, 3, 0, 6, 7, 8], [3, 7, 2, 4, 5, 0, 6, 8, 1], [1, 5, 2, 4, 3, 6, 0, 7, 8], [0, 4, 5, 3, 6, 8, 1, 7, 2], [1, 0, 2, 3, 4, 5, 6, 7, 8], [1, 0, 2, 3, 5, 6, 7, 8, 4], [1, 0, 2, 4, 6, 7, 8, 3, 5], [1, 0, 3, 5, 6, 7, 8, 4, 2], [1, 0, 2, 5, 7, 6, 3, 8, 4], [1, 0, 2, 6, 7, 8, 3, 4, 5], [1, 0, 3, 5, 7, 8, 2, 4, 6], [1, 0, 3, 5, 7, 8, 2, 4, 6], [1, 0, 3, 5, 7, 8, 2, 6, 4], [1, 0, 3, 6, 8, 4, 7, 2, 5], [1, 0, 4, 6, 7, 2, 8, 5, 3], [1, 4, 2, 3, 0, 5, 6, 7, 8], [1, 0, 4, 7, 8, 3, 6, 2, 5], [1, 0, 4, 7, 8, 2, 3, 5, 6], [1, 0, 5, 7, 8, 2, 4, 6, 3], [2, 0, 5, 6, 8, 1, 4, 7, 3], [3, 0, 5, 7, 8, 2, 1, 4, 6], [1, 0, 5, 7, 8, 2, 4, 6, 3], [1, 0, 5, 7, 8, 2, 6, 3, 4], [2, 0, 4, 5, 8, 1, 7, 6, 3], [1, 0, 6, 3, 5, 7, 2, 8, 4], [1, 0, 7, 4, 6, 8, 2, 3, 5], [1, 0, 4, 7, 5, 8, 2, 3, 6], [1, 0, 7, 8, 3, 6, 2, 4, 5], [1, 0, 5, 8, 2, 7, 3, 6, 4], [1, 0, 5, 7, 3, 4, 8, 2, 6], [1, 0, 6, 7, 5, 2, 8, 3, 4], [1, 0, 5, 7, 3, 6, 8, 2, 4], [1, 3, 2, 0, 4, 5, 6, 7, 8], [4, 1, 5, 0, 2, 6, 7, 8, 3], [3, 1, 6, 0, 4, 7, 8, 2, 5], [5, 1, 6, 0, 3, 7, 8, 2, 4], [5, 2, 7, 0, 6, 4, 3, 8, 1], [2, 1, 4, 5, 3, 0, 6, 7, 8], [1, 0, 7, 8, 3, 2, 5, 6, 4], [3, 0, 4, 8, 1, 2, 7, 5, 6], [2, 0, 5, 8, 4, 1, 7, 6, 3], [2, 0, 3, 8, 4, 5, 1, 6, 7], [2, 0, 4, 8, 1, 7, 3, 6, 5], [2, 1, 3, 4, 0, 5, 6, 7, 8], [4, 1, 5, 2, 0, 6, 7, 8, 3], [2, 0, 4, 8, 1, 7, 6, 3, 5], [2, 0, 8, 7, 1, 5, 6, 3, 4], [2, 0, 8, 7, 1, 5, 4, 6, 3], [2, 4, 3, 1, 5, 0, 6, 7, 8], [3, 0, 4, 8, 1, 7, 2, 5, 6], [2, 0, 5, 8, 1, 7, 3, 4, 6], [3, 0, 5, 8, 1, 7, 6, 2, 4], [1, 0, 6, 2, 8, 3, 7, 4, 5], [1, 0, 5, 3, 7, 4, 8, 2, 6], [1, 4, 2, 3, 0, 5, 6, 7, 8], [5, 1, 6, 4, 0, 3, 7, 8, 2], [2, 0, 4, 3, 8, 5, 1, 6, 7], [2, 0, 6, 5, 8, 1, 3, 7, 4], [1, 0, 7, 4, 8, 2, 6, 3, 5], [4, 1, 3, 2, 5, 0, 6, 7, 8], [2, 0, 4, 5, 8, 1, 7, 6, 3], [2, 0, 5, 6, 8, 1, 7, 3, 4], [2, 0, 5, 4, 8, 1, 7, 3, 6], [1, 5, 2, 3, 4, 0, 6, 7, 8], [1, 0, 7, 4, 5, 8, 3, 2, 6], [3, 0, 4, 2, 5, 8, 1, 6, 7], [3, 0, 4, 5, 6, 8, 1, 7, 2], [1, 5, 2, 4, 3, 0, 6, 7, 8], [2, 0, 5, 6, 3, 8, 4, 1, 7], [2, 0, 7, 1, 5, 8, 3, 4, 6], [2, 0, 8, 3, 6, 7, 1, 5, 4], [1, 2, 0, 3, 4, 5, 6, 7, 8], [4, 1, 0, 2, 5, 6, 8, 7, 3], [5, 2, 0, 1, 6, 7, 8, 3, 4], [5, 1, 0, 3, 6, 8, 7, 2, 4], [5, 1, 0, 2, 6, 7, 4, 8, 3], [4, 1, 0, 6, 8, 7, 2, 3, 5], [6, 1, 0, 4, 7, 8, 2, 5, 3], [3, 2, 0, 7, 8, 6, 1, 4, 5], [6, 1, 0, 4, 7, 8, 2, 5, 3], [6, 1, 0, 3, 7, 5, 8, 2, 4], [3, 1, 0, 5, 7, 4, 8, 2, 6], [3, 2, 4, 1, 0, 5, 6, 7, 8], [4, 6, 1, 5, 0, 3, 7, 8, 2], [3, 2, 0, 4, 8, 5, 1, 6, 7], [5, 1, 0, 7, 8, 2, 3, 6, 4], [4, 1, 0, 7, 8, 2, 6, 3, 5], [2, 3, 1, 4, 5, 0, 6, 7, 8], [6, 2, 0, 5, 8, 1, 7, 4, 3], [5, 3, 0, 4, 8, 1, 7, 2, 6], [6, 2, 0, 5, 8, 1, 7, 4, 3], [4, 1, 0, 6, 2, 7, 5, 8, 3], [4, 1, 5, 3, 2, 0, 6, 7, 8], [4, 1, 0, 7, 5, 8, 3, 2, 6], [6, 1, 0, 7, 3, 8, 2, 4, 5], [7, 2, 0, 6, 3, 8, 1, 5, 4], [7, 2, 0, 6, 3, 5, 8, 1, 4], [5, 1, 0, 7, 4, 6, 8, 2, 3], [7, 2, 0, 6, 3, 4, 8, 1, 5], [2, 1, 3, 0, 4, 5, 6, 7, 8], [6, 3, 1, 0, 4, 5, 7, 8, 2], [6, 3, 1, 0, 5, 7, 8, 2, 4], [6, 3, 2, 0, 4, 5, 8, 1, 7], [3, 6, 1, 0, 4, 7, 5, 8, 2], [4, 3, 1, 5, 2, 0, 6, 7, 8], [6, 5, 2, 0, 4, 8, 3, 1, 7], [4, 2, 3, 0, 8, 7, 1, 5, 6], [3, 7, 2, 0, 6, 8, 1, 4, 5], [4, 6, 1, 0, 7, 3, 8, 2, 5], [4, 6, 1, 0, 7, 3, 8, 2, 5], [2, 3, 1, 4, 0, 5, 6, 7, 8], [5, 3, 6, 1, 0, 4, 7, 8, 2], [5, 3, 6, 1, 0, 7, 8, 2, 4], [4, 3, 6, 2, 0, 5, 8, 1, 7], [4, 2, 7, 3, 0, 6, 5, 8, 1], [3, 2, 4, 1, 5, 0, 6, 7, 8], [5, 4, 2, 7, 3, 0, 6, 8, 1], [3, 4, 2, 5, 1, 6, 0, 7, 8], [3, 0, 8, 1, 7, 2, 6, 4, 5]]

private lemma check9 :
    (genCanonTrees 9).length = table9.length ∧
    ((genCanonTrees 9).zip table9).all (fun p => checkGraceful 9 p.1 p.2) = true := by
  decide +kernel

end RingelHelpers

theorem solution (T : SimpleGraph (Fin (8 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 8 + 1) → Finset (Sym2 (Fin (2 * 8 + 1)))),
      let KN : SimpleGraph (Fin (2 * 8 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (8 + 1) → Fin (2 * 8 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (8 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i := by
  obtain ⟨lt₀, hnd₀, hall₀, hadj₀⟩ := nodup_verts_of_buildLTree hT 0
  let lt := sortLTree lt₀
  have hnd : lt.verts.Nodup := (sortLTree_perm_verts lt₀).nodup_iff.mpr hnd₀
  have hall : ∀ w, w ∈ lt.verts := fun w => (sortLTree_perm_verts lt₀).mem_iff.mpr (hall₀ w)
  have hadj : ∀ e ∈ lt.adjPairs, T.Adj e.1 e.2 := fun e he => hadj₀ e (sortLTree_adjPairs_sub lt₀ e he)
  have hlt_len : lt.verts.length = 9 := by
    have h1 : lt.verts.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w =>
      List.mem_toFinset.mpr (hall w)
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have hmem : lt.forget ∈ genCanonTrees 9 :=
    mem_genCanonTrees (by decide) (sortLTree_isCanon lt₀) (by rw [← LTree.verts_length_eq_size, hlt_len])
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hlen_eq : (genCanonTrees 9).length = table9.length := check9.1
  let lbl := table9[idx]'(hlen_eq ▸ hidx_lt)
  have hchk : checkGraceful 9 lt.forget lbl = true := by
    have hall_zip := List.all_eq_true.mp check9.2
    have hpair_mem : (lt.forget, lbl) ∈ (genCanonTrees 9).zip table9 := by
      rw [← hidx_eq]
      exact list_getElem_mem_zip hidx_lt (by omega)
    exact hall_zip _ hpair_mem
  obtain ⟨g, hg_inj, hg_dist⟩ := graceful_of_checkGraceful T lt hnd hall hadj lbl hchk
  exact graceful_implies_ringel (by decide) T hT g hg_inj hg_dist
