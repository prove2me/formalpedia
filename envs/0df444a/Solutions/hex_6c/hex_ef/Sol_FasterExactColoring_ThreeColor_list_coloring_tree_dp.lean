-- Prove2me | solution 1 for FasterExactColoring.ThreeColor.list_coloring_tree_dp
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T18:13:00.891647+00:00
-- url     : https://prove2.me/submissions/ac1f6144-f60c-42d5-a593-54351ea56f29

import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_05.hex_8a.Def_FasterExactColoring_ThreeColor_RuntimeBounds
import Definitions.hex_ed.hex_19.Def_FasterExactColoring_ThreeColor_Decompositions

namespace FasterExactColoring.ThreeColor

private abbrev BagState {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n)) :=
  (v : X) → {c : Fin k // c ∈ L v}

private def locallyProper {n k : ℕ} (G : GraphInput n) {L : Fin n → Finset (Fin k)}
    {X : Finset (Fin n)} (f : BagState L X) : Prop :=
  ∀ u v : X, G.graph.Adj u.val v.val → (f u).val ≠ (f v).val

private def agree {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    (f : BagState L X) (g : BagState L Y) : Prop :=
  ∀ v (hvX : v ∈ X) (hvY : v ∈ Y), (f ⟨v, hvX⟩).val = (g ⟨v, hvY⟩).val

private theorem agree_symm {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    {f : BagState L X} {g : BagState L Y} (h : agree f g) : agree g f :=
  fun v hy hx => (h v hx hy).symm

private theorem agreeAlong {n k : ℕ} {ι : Type} {T : SimpleGraph ι}
    {L : Fin n → Finset (Fin k)} {X : ι → Finset (Fin n)} {v : Fin n}
    (f : ∀ i, BagState L (X i)) (he : ∀ i j, T.Adj i j → agree (f i) (f j))
    {a b : ι} (p : T.Walk a b) (hp : ∀ i ∈ p.support, v ∈ X i) :
    (f a ⟨v, hp a p.start_mem_support⟩).val = (f b ⟨v, hp b p.end_mem_support⟩).val := by
  induction p with
  | nil => rfl
  | @cons i j l e q ih =>
    have hq : ∀ s ∈ q.support, v ∈ X s := by
      intro s hs
      exact hp s (by simp [hs])
    exact (he i j e v _ (hq j q.start_mem_support)).trans (ih hq)

private theorem exists_bagStates_iff {n k : ℕ} (G : GraphInput n)
    (L : Fin n → Finset (Fin k)) (D : TreeData n) (hD : D.valid G) :
    (∃ f : ∀ i, BagState L (D.bag i), (∀ i, locallyProper G (f i)) ∧
      ∀ i j, D.tree.graph.Adj i j → agree (f i) (f j)) ↔ listColorable G L := by
  rcases hD with ⟨htree, hcover, hedge, hpath⟩
  constructor
  · rintro ⟨f, hproper, hadj⟩
    classical
    choose bagOf hmem using hcover
    let col : Fin n → Fin k := fun v => (f (bagOf v) ⟨v, hmem v⟩).val
    have restrict (i : Fin D.count) (v : Fin n) (hv : v ∈ D.bag i) :
        col v = (f i ⟨v, hv⟩).val := by
      obtain ⟨p, hp⟩ := (htree.connected.preconnected (bagOf v) i).exists_isPath
      have hv' : ∀ j ∈ p.support, v ∈ D.bag j := fun j hj =>
        hpath (bagOf v) j i p hp hj (Finset.mem_inter.mpr ⟨hmem v, hv⟩)
      exact agreeAlong f hadj p hv'
    refine ⟨col, ?_, fun v => (f (bagOf v) ⟨v, hmem v⟩).property⟩
    intro u v e
    obtain ⟨i, hu, hv⟩ := hedge u v e
    rw [restrict i u hu, restrict i v hv]
    exact hproper i ⟨u, hu⟩ ⟨v, hv⟩ e
  · rintro ⟨col, hproper, hL⟩
    exact ⟨fun _ v => ⟨col v, hL v⟩, fun _ u v => hproper u v, fun _ _ _ _ _ _ => rfl⟩

/-- Feasibility of the active part of the tree with one unary table at each bag. -/
private def feasible {ι : Type} {T : SimpleGraph ι} {n k : ℕ}
    {L : Fin n → Finset (Fin k)} {X : ι → Finset (Fin n)} (S : Finset ι)
    (P : ∀ i, BagState L (X i) → Prop) : Prop :=
  ∃ f : ∀ i ∈ S, BagState L (X i), (∀ i hi, P i (f i hi)) ∧
    ∀ i hi j hj, T.Adj i j → agree (f i hi) (f j hj)

private def updateParent {ι : Type} {n k : ℕ}
    {L : Fin n → Finset (Fin k)} {X : ι → Finset (Fin n)}
    (leaf parent : ι) (P : ∀ i, BagState L (X i) → Prop)
    (i : ι) (a : BagState L (X i)) : Prop :=
  P i a ∧ (i = parent → ∃ b, P leaf b ∧ agree b a)

private theorem feasible_erase {ι : Type} [DecidableEq ι] {T : SimpleGraph ι} {n k : ℕ}
    {L : Fin n → Finset (Fin k)} {X : ι → Finset (Fin n)}
    {S : Finset ι} {leaf parent : ι} (hl : leaf ∈ S) (hp : parent ∈ S)
    (he : T.Adj leaf parent) (hu : ∀ i ∈ S, T.Adj leaf i → i = parent)
    (P : ∀ i, BagState L (X i) → Prop) :
    feasible (T := T) S P ↔ feasible (T := T) (S.erase leaf) (updateParent leaf parent P) := by
  have hp' : parent ∈ S.erase leaf := Finset.mem_erase.mpr ⟨he.ne.symm, hp⟩
  constructor
  · rintro ⟨f, hf, ha⟩
    refine ⟨fun i hi => f i (Finset.mem_of_mem_erase hi), fun i hi => ⟨hf i _, ?_⟩, ?_⟩
    · intro hi_parent
      subst i
      exact ⟨f leaf hl, hf leaf hl, ha leaf hl parent hp he⟩
    · intro i hi j hj hij
      exact ha i _ j _ hij
  · rintro ⟨f, hf, ha⟩
    obtain ⟨b, hb, hab⟩ := (hf parent hp').2 rfl
    let g (i : ι) (hi : i ∈ S) : BagState L (X i) :=
      if h : i = leaf then h.symm ▸ b else f i (Finset.mem_erase.mpr ⟨h, hi⟩)
    have gl : g leaf hl = b := by simp [g]
    have gr (i : ι) (hi : i ∈ S) (hne : i ≠ leaf) :
        g i hi = f i (Finset.mem_erase.mpr ⟨hne, hi⟩) := by simp [g, hne]
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      by_cases h : i = leaf
      · subst i
        exact gl.symm ▸ hb
      · rw [gr i hi h]
        exact (hf i _).1
    · intro i hi j hj hij
      by_cases h₁ : i = leaf
      · subst i
        have h₂ : j = parent := hu j hj hij
        subst j
        rw [gl, gr parent hp he.ne.symm]
        exact hab
      · by_cases h₂ : j = leaf
        · subst j
          have h₃ : i = parent := hu i hi hij.symm
          subst i
          rw [gl, gr parent hp he.ne.symm]
          exact agree_symm hab
        · rw [gr i hi h₁, gr j hj h₂]
          exact ha i _ j _ hij

private def restrictState {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} (h : X ⊆ Y) (f : BagState L Y) : BagState L X :=
  fun v => f ⟨v, h v.prop⟩

private theorem agree_iff_restrict {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} (f : BagState L X) (g : BagState L Y) :
    agree f g ↔ restrictState Finset.inter_subset_left f =
      restrictState Finset.inter_subset_right g := by
  constructor
  · intro h
    funext v
    exact Subtype.ext (h v.val (Finset.mem_inter.mp v.prop).1 (Finset.mem_inter.mp v.prop).2)
  · intro h v hx hy
    exact congrArg (fun a => (a ⟨v, Finset.mem_inter.mpr ⟨hx, hy⟩⟩).val) h

private theorem state_card_bound {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n))
    (a : ℕ) (ha : ∀ v ∈ X, (L v).card ≤ a) : Fintype.card (BagState L X) ≤ a ^ X.card := by
  rw [Fintype.card_pi, ← Fintype.card_coe X]
  calc
    _ ≤ ∏ _v : X, a := Finset.prod_le_prod' fun v _ => by
      rw [Fintype.card_coe (L v)]
      exact ha v v.prop
    _ = _ := by simp

open MinrankTW in
private theorem execute_deterministic (P : List Instr) (x : List ℕ) (t : ℕ) :
    execute (P.map Sum.inl) x (fun _ => false) t =
      (run P ⟨0, initialMemory x⟩ t, runCost P ⟨0, initialMemory x⟩ t) := by
  have hcore : coreProgram (P.map Sum.inl) = P := by
    simp [coreProgram, List.map_map, Function.comp_def]
  have hstep (c : Config) : step (P.map Sum.inl) false c = MinrankTW.step P c := by
    simp only [step, List.getElem?_map, hcore]
    cases P[c.pc]? <;> rfl
  have hcost (c : Config) : stepCost (P.map Sum.inl) c = MinrankTW.stepCost P c := by
    simp only [stepCost, List.getElem?_map, hcore]
    cases P[c.pc]? <;> rfl
  have hrun (c : Config) (u : ℕ) : run P c (u+1) = MinrankTW.step P (run P c u) := by
    induction u generalizing c with
    | zero => rfl
    | succ u ih => exact ih (MinrankTW.step P c)
  have hrunCost (c : Config) (u : ℕ) :
      runCost P c (u+1) = runCost P c u + MinrankTW.stepCost P (run P c u) := by
    induction u generalizing c with
    | zero => simp [runCost, run]
    | succ u ih =>
      change MinrankTW.stepCost P c + runCost P (MinrankTW.step P c) (u + 1) =
        MinrankTW.stepCost P c + runCost P (MinrankTW.step P c) u +
          MinrankTW.stepCost P (run P (MinrankTW.step P c) u)
      rw [ih, Nat.add_assoc]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [execute, ih]
    simp only [hstep, hcost, hrun, hrunCost]

open MinrankTW in
private theorem runWithin_of_haltsWithin {P : List Instr} {x : List ℕ} {B : ℕ} {Q : Prop}
    (h : HaltsWithin P (initialMemory x) B
      (fun mem => mem 1 = 1 ∧ ((mem 16 = 1 ∧ Q) ∨ (mem 16 = 0 ∧ ¬ Q)))) :
    runWithin (P.map Sum.inl) x (inputCost x + B + 11 : ℕ) (answers Q) := by
  obtain ⟨t, hh, hb, hlen, hv⟩ := h
  refine ⟨t, ?_⟩
  rw [execute_deterministic]
  let c := run P ⟨0, initialMemory x⟩ t
  change IsHalted P c at hh
  change c.mem 1 = 1 at hlen
  change (c.mem 16 = 1 ∧ Q) ∨ (c.mem 16 = 0 ∧ ¬ Q) at hv
  refine ⟨?_, ?_, ?_⟩
  · change halted (P.map Sum.inl) c
    unfold halted
    simp only [List.getElem?_map]
    rcases hh with he | he <;> simp [he]
  · norm_cast
    change inputCost x + runCost P ⟨0, initialMemory x⟩ t + outputCost c ≤ _
    have hout : outputCost c ≤ 11 := by
      rcases hv with ⟨he, _⟩ | ⟨he, _⟩ <;> simp [outputCost, hlen, he, logLen] <;> decide
    omega
  · change answers Q (output c)
    rcases hv with ⟨he, hq⟩ | ⟨he, hq⟩
    · exact Or.inl ⟨by simp [output, hlen, he], hq⟩
    · exact Or.inr ⟨by simp [output, hlen, he], hq⟩

private def leafEdge {ι : Type} (T : SimpleGraph ι) (S : Finset ι) (l p : ι) : Prop :=
  l ∈ S ∧ p ∈ S ∧ T.Adj l p ∧ ∀ i ∈ S, T.Adj l i → i = p

private theorem exists_leafEdge {ι : Type} [DecidableEq ι] {T : SimpleGraph ι}
    {S : Finset ι} (ht : (T.induce (S : Set ι)).IsTree) (hS : 1 < S.card) :
    ∃ l p, leafEdge T S l p := by
  classical
  let _ : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hS)
  obtain ⟨l, hl⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, he, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  exact ⟨l, p, l.prop, p.prop, he, fun i hi hi' => congrArg Subtype.val (hu ⟨i, hi⟩ hi')⟩

private theorem tree_erase_leaf {ι : Type} [DecidableEq ι] {T : SimpleGraph ι}
    {S : Finset ι} {l p : ι} (ht : (T.induce (S : Set ι)).IsTree) (hleaf : leafEdge T S l p) :
    (T.induce ((S.erase l : Finset ι) : Set ι)).IsTree := by
  classical
  obtain ⟨hl, hp, he, huniq⟩ := hleaf
  let T' := T.induce (S : Set ι)
  let l' : S := ⟨l, hl⟩
  let p' : S := ⟨p, hp⟩
  have hdegree : T'.degree l' = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨p', he, fun i hi => Subtype.ext (huniq i i.prop hi)⟩
  have hc := ht.connected.induce_compl_singleton_of_degree_eq_one hdegree
  let f : T'.induce ({l'}ᶜ : Set S) →g T.induce ((S.erase l : Finset ι) : Set ι) :=
    { toFun := fun s => ⟨s.val.val, Finset.mem_erase.mpr
        ⟨fun heq => s.prop (Subtype.ext heq), s.val.prop⟩⟩
      map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    intro i
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp i.prop
    exact ⟨⟨⟨i, hi⟩, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
  exact ⟨SimpleGraph.Connected.map f hf hc, ht.isAcyclic.embedding (T.induceHomOfLE (fun _ h => Finset.mem_of_mem_erase h))⟩

private def firstLeaf {b : ℕ} (T : GraphInput b) (S : Finset (Fin b)) :
    Option (Fin b × Fin b) :=
  ((List.finRange b).flatMap fun l => (List.finRange b).map fun p => (l, p)).find?
    fun (l, p) => decide (l ∈ S ∧ p ∈ S ∧ T.graph.Adj l p ∧
      ∀ i ∈ S, T.graph.Adj l i → i = p)

private theorem firstLeaf_spec {b : ℕ} {T : GraphInput b} {S : Finset (Fin b)}
    {l p : Fin b} (h : firstLeaf T S = some (l, p)) : leafEdge T.graph S l p := by
  simpa [leafEdge] using List.find?_some h

private theorem firstLeaf_complete {b : ℕ} {T : GraphInput b} {S : Finset (Fin b)}
    (h : ∃ l p, leafEdge T.graph S l p) : (firstLeaf T S).isSome := by
  obtain ⟨l, p, hlp⟩ := h
  rw [firstLeaf, List.find?_isSome]
  exact ⟨(l, p), by simp, decide_eq_true hlp⟩

private def projectTable {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} (P : Finset (BagState L X)) : Finset (BagState L (X ∩ Y)) :=
  P.image (restrictState Finset.inter_subset_left)

private def eliminateTable {b n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X : Fin b → Finset (Fin n)} (l p : Fin b) (A : ∀ i, Finset (BagState L (X i)))
    (i : Fin b) : Finset (BagState L (X i)) :=
  if i = p then
    (A i).filter fun f => restrictState Finset.inter_subset_right f ∈
      projectTable (Y := X i) (A l)
  else A i

private theorem mem_eliminateTable {b n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X : Fin b → Finset (Fin n)} (l p : Fin b) (A : ∀ i, Finset (BagState L (X i)))
    (i : Fin b) (f : BagState L (X i)) :
    f ∈ eliminateTable l p A i ↔ updateParent l p (fun j g => g ∈ A j) i f := by
  by_cases h : i = p
  · subst i
    simp [eliminateTable, projectTable, updateParent, agree_iff_restrict]
  · simp [eliminateTable, h, updateParent]

private def feasibleTable {b n k : ℕ} {T : SimpleGraph (Fin b)}
    {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)} (S : Finset (Fin b))
    (A : ∀ i, Finset (BagState L (X i))) : Prop :=
  feasible (T := T) S (fun i f => f ∈ A i)

private theorem feasible_eliminateTable {b n k : ℕ} {T : SimpleGraph (Fin b)}
    {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)} {S : Finset (Fin b)}
    {l p : Fin b} (h : leafEdge T S l p) (A : ∀ i, Finset (BagState L (X i))) :
    feasibleTable (T := T) S A ↔ feasibleTable (T := T) (S.erase l) (eliminateTable l p A) := by
  rcases h with ⟨hl, hp, he, hu⟩
  simpa only [feasibleTable, feasible, mem_eliminateTable] using
    feasible_erase hl hp he hu (fun i f => f ∈ A i)

private def decideTables {b n k : ℕ} (T : GraphInput b) {L : Fin n → Finset (Fin k)}
    {X : Fin b → Finset (Fin n)} :
    ℕ → Finset (Fin b) → (∀ i, Finset (BagState L (X i))) → Bool
  | 0, _, _ => false
  | fuel + 1, S, A =>
    if S.card ≤ 1 then decide (∀ i ∈ S, (A i).Nonempty)
    else match firstLeaf T S with
      | none => false
      | some (l, p) => decideTables T fuel (S.erase l) (eliminateTable l p A)

private theorem decideTables_correct {b n k : ℕ} (T : GraphInput b)
    {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)}
    (fuel : ℕ) (S : Finset (Fin b)) (hs : S.card ≤ fuel)
    (ht : (T.graph.induce (S : Set (Fin b))).IsTree) (A : ∀ i, Finset (BagState L (X i))) :
    decideTables T fuel S A = true ↔ feasibleTable (T := T.graph) S A := by
  induction fuel generalizing S A with
  | zero =>
    have ⟨i⟩ := ht.connected.nonempty
    have : 0 < S.card := Finset.card_pos.mpr ⟨i, i.prop⟩
    omega
  | succ fuel ih =>
    rw [decideTables]
    split
    · next hS =>
      rw [decide_eq_true_eq]
      constructor
      · intro h
        classical
        choose f hf using h
        refine ⟨f, hf, fun i hi j hj e => ?_⟩
        exact (e.ne ((Finset.card_le_one.mp hS) i hi j hj)).elim
      · rintro ⟨f, hf, _⟩ i hi
        exact ⟨f i hi, hf i hi⟩
    · next hS =>
      have hl := firstLeaf_complete (exists_leafEdge ht (by omega))
      cases he : firstLeaf T S with
      | none => simp [he] at hl
      | some lp =>
        obtain ⟨l, p⟩ := lp
        have h := firstLeaf_spec he
        have hs' : (S.erase l).card ≤ fuel := by rw [Finset.card_erase_of_mem h.1]; omega
        rw [ih _ hs' (tree_erase_leaf ht h)]
        exact (feasible_eliminateTable h A).symm

private def localTable {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (X : Finset (Fin n)) : Finset (BagState L X) :=
  Finset.univ.filter fun f => ∀ u v : X, G.graph.Adj u.val v.val → (f u).val ≠ (f v).val

private def listColoringDP {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : Bool :=
  decideTables D.tree D.count Finset.univ (fun i => localTable G L (D.bag i))

private theorem listColoringDP_correct {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) (hD : D.valid G) : listColoringDP G L D = true ↔ listColorable G L := by
  have ht : (D.tree.graph.induce ((Finset.univ : Finset (Fin D.count)) : Set (Fin D.count))).IsTree := by
    rw [Finset.coe_univ]
    exact (D.tree.graph.induceUnivIso.isTree_iff).mpr hD.1
  unfold listColoringDP
  rw [decideTables_correct _ _ _ (by simp) ht, ← exists_bagStates_iff G L D hD]
  change (∃ f : ∀ i ∈ (Finset.univ : Finset (Fin D.count)), BagState L (D.bag i), _) ↔ _
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨fun i => f i (Finset.mem_univ i), fun i => (Finset.mem_filter.mp (hf i _)).2,
      fun i j e => he i _ j _ e⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨fun i _ => f i, fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i⟩,
      fun i _ j _ e => he i j e⟩

private def maxBag {n b : ℕ} (X : Fin b → Finset (Fin n)) : ℕ :=
  (List.finRange b).foldl (fun a i => max a (X i).card) 0

private theorem le_maxBag {n b : ℕ} (X : Fin b → Finset (Fin n)) (i : Fin b) :
    (X i).card ≤ maxBag X := by
  have aux (l : List (Fin b)) (a : ℕ) :
      a ≤ l.foldl (fun j v => max j (X v).card) a ∧
      ∀ v ∈ l, (X v).card ≤ l.foldl (fun j w => max j (X w).card) a := by
    induction l generalizing a with
    | nil => simp
    | cons u l ih =>
      obtain ⟨h₁, h₂⟩ := ih (max a (X u).card)
      refine ⟨(le_max_left ..).trans h₁, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with (rfl | hv)
      · exact (le_max_right ..).trans h₁
      · exact h₂ _ hv
  exact (aux _ 0).2 i (List.mem_finRange i)

private theorem list_card_le_codeLength {n k : ℕ} (L : Fin n → Finset (Fin k)) (v : Fin n) :
    (L v).card ≤ (listCode L).length := by
  let row (u : Fin n) := (L u).card :: ((L u).sort (· ≤ ·)).map Fin.val
  have hrow : (row v).length ∈ (List.finRange n).map (fun u => (row u).length) :=
    List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  have hl := List.single_le_sum (fun x _ => Nat.zero_le x) _ hrow
  change (L v).card ≤ (k :: (List.finRange n).flatMap row).length
  rw [List.length_cons, List.length_flatMap]
  simp [row] at hl ⊢
  omega

private theorem widthFactor_nat {k m : ℕ} :
    widthFactor k ((m : ℤ) - 1) = ↑((max 1 k) ^ (m - 1)) := by
  have h : max 0 (((m : ℤ) - 1 : ℤ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    cases m with
    | zero => norm_num
    | succ m => simp
  rw [widthFactor, h, Real.rpow_natCast, Nat.cast_pow, Nat.cast_max, Nat.cast_one]

private theorem bag_rows_bound {n b k : ℕ} {X : Fin b → Finset (Fin n)} (i : Fin b)
    {a B : ℕ} (ha : 1 ≤ a) (hk : a ≤ max 1 k) (hB : a ≤ B) :
    (↑(a ^ (X i).card) : ℝ) ≤ (B : ℝ) * widthFactor k (bagWidth X) := by
  have hpow : a ^ (X i).card ≤ a ^ maxBag X := Nat.pow_le_pow_right ha (le_maxBag X i)
  have hn : a ^ maxBag X ≤ B * (max 1 k) ^ (maxBag X - 1) := by
    cases hm : maxBag X with
    | zero => simpa using ha.trans hB
    | succ m =>
      simp only [Nat.add_one_sub_one, pow_succ']
      exact Nat.mul_le_mul hB (Nat.pow_le_pow_left hk _)
  change (↑(a ^ (X i).card) : ℝ) ≤ (B : ℝ) * widthFactor k ((maxBag X : ℤ) - 1)
  rw [widthFactor_nat, ← Nat.cast_mul]
  exact_mod_cast hpow.trans hn

/-- Ranks in the sorted input lists give a dense address space for a bag or separator. -/
private def stateDigits {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) : List ℕ :=
  List.ofFn fun i : Fin X.card =>
    let v := X.orderIsoOfFin rfl i
    ((L v).orderIsoOfFin rfl).symm (f v) |>.val

private theorem stateDigits_lt {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) {a : ℕ} (ha : ∀ v ∈ X, (L v).card ≤ a) :
    ∀ d ∈ stateDigits f, d < a := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact Nat.lt_of_lt_of_le (Fin.isLt _) (ha _ (X.orderIsoOfFin rfl i).property)

private theorem stateDigits_injective {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X : Finset (Fin n)} : Function.Injective (stateDigits (L := L) (X := X)) := by
  intro f g h
  have hfg := List.ofFn_inj.mp h
  funext v
  let i := (X.orderIsoOfFin rfl).symm v
  have hval := congrFun hfg i
  dsimp at hval
  have hvi : X.orderIsoOfFin rfl i = v := (X.orderIsoOfFin rfl).apply_symm_apply v
  revert hval
  change ((((L (X.orderIsoOfFin rfl i)).orderIsoOfFin rfl).symm
    (f (X.orderIsoOfFin rfl i))).val = (((L (X.orderIsoOfFin rfl i)).orderIsoOfFin rfl).symm
    (g (X.orderIsoOfFin rfl i))).val) → _
  rw [hvi]
  exact fun hr => ((L v).orderIsoOfFin rfl).symm.injective (Fin.ext hr)

private def stateAddress {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (a : ℕ) (f : BagState L X) : ℕ := Nat.ofDigits a (stateDigits f)

private theorem stateAddress_lt {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    {a : ℕ} (ha : 1 ≤ a) (hbound : ∀ v ∈ X, (L v).card ≤ a) (f : BagState L X) :
    stateAddress a f < a ^ X.card := by
  have h := stateDigits_lt f hbound
  by_cases h1 : 1 < a
  · simpa [stateAddress, stateDigits] using Nat.ofDigits_lt_base_pow_length h1 h
  · have ha1 : a = 1 := by omega
    subst a
    suffices hzero : Nat.ofDigits (1 : ℕ) (stateDigits f) = 0 by simp [stateAddress, hzero]
    generalize stateDigits f = l at h ⊢
    induction l with
    | nil => rfl
    | cons d l ih =>
      have hmem : d < 1 := h d List.mem_cons_self
      rw [Nat.ofDigits_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      omega

private theorem stateAddress_injective {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X : Finset (Fin n)} {a : ℕ} (ha : 1 ≤ a) (hbound : ∀ v ∈ X, (L v).card ≤ a) :
    Function.Injective (stateAddress (L := L) (X := X) a) := by
  intro f g h
  apply stateDigits_injective
  by_cases h1 : 1 < a
  · exact Nat.ofDigits_inj_of_len_eq h1 (by simp [stateDigits])
      (stateDigits_lt f hbound) (stateDigits_lt g hbound) h
  · have ha1 : a = 1 := by omega
    subst a
    have eqZero (q : BagState L X) : stateDigits q = List.replicate X.card 0 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨List.length_ofFn, fun d hd => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (stateDigits_lt q hbound d hd))⟩
    exact (eqZero f).trans (eqZero g).symm

open MinrankTW RAMLib in
private def mulSmall : Stmt :=
  .seq (.const 6 0) (.seq (.mov 2 7 5)
    (.whileNz 2 7 (.seq (.add 6 6 4) (.dec 3 7))))

private def mulMem (m : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  Function.update (Function.update m 6 (m 4 * (m 5 - j))) 7 j

open MinrankTW RAMLib in
private theorem exec_mulSmall {P : List Instr} {base B : ℕ} {m : ℕ → ℕ}
    (hcode : Contains P base mulSmall) (hz : m 2 = 0) (ho : m 3 = 1)
    (hbase : base + mulSmall.len ≤ B) (hB : 7 ≤ B)
    (ha : m 4 ≤ B) (hb : m 5 ≤ B) (hab : m 4 * m 5 ≤ B) :
    ∃ steps ≤ 4 * m 5 + 3, Exec P base mulSmall.len B m (mulMem m 0) steps := by
  let body := Stmt.seq (.add 6 6 4) (.dec 3 7)
  let init := Function.update m 6 0
  have h1 := Exec.const (B := B) (m := m) hcode.seq_left (show 6 ≤ B by omega) (Nat.zero_le B)
  have h2 := Exec.mov (B := B) (m := init) hcode.seq_right.seq_left (show 7 ≤ B by omega)
    (show 5 ≤ B by omega) (show 2 ≤ B by omega) (by simpa [init] using hz)
    (by simpa [init] using hb)
  have h2' : Exec P (base + 1) 1 B init (mulMem m (m 5)) 1 := by
    simpa [mulSmall, mulMem, Stmt.len, init] using h2
  have hwhile : Contains P (base + 2) (.whileNz 2 7 body) := by
    simpa [mulSmall, body, Stmt.len, Stmt.mov, Nat.add_assoc] using hcode.seq_right.seq_right
  simp only [mulSmall, Stmt.len, Stmt.mov, Stmt.dec] at hbase
  let I (m' : ℕ → ℕ) := ∃ j ≤ m 5, m' = mulMem m j
  obtain ⟨out, t, ht, hrun, hout, hdone⟩ := Exec.whileNz_ind hwhile hB
    (by omega) (by dsimp [body, Stmt.len, Stmt.dec]; omega) I (fun m' => m' 7) 2
    (by
      rintro m' ⟨j, hj, rfl⟩ hne
      have hj0 : j ≠ 0 := by simpa [mulMem] using hne
      have hjB := hj.trans hb
      have hacc : m 4 * (m 5 - j) ≤ B :=
        (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hab
      have hAdd : Contains P (base + 2 + 1) (.add 6 6 4) := hwhile.whileNz_body.seq_left
      have hadd := Exec.add (B := B) (m := mulMem m j) hAdd (by omega) (by omega) (by omega)
        (by simpa [mulMem] using hacc) (by simpa [mulMem] using ha)
      let m₁ := Function.update (mulMem m j) 6 (m 4 * (m 5 - j) + m 4)
      have hadd' : Exec P (base + 2 + 1) 1 B (mulMem m j) m₁ 1 := by
        simpa [m₁, mulMem] using hadd
      have hSub : Contains P (base + 2 + 1 + 1) (.dec 3 7) := hwhile.whileNz_body.seq_right
      have hsub := Exec.dec (B := B) (m := m₁) hSub hB (by omega) (by omega)
        (by simpa [m₁, mulMem] using ho) (by simpa [m₁, mulMem] using hjB)
      have hmem : Function.update m₁ 7 (m₁ 7 - 1) = mulMem m (j - 1) := by
        have he : m 5 - (j - 1) = m 5 - j + 1 := by omega
        funext r
        by_cases h7 : r = 7
        · subst r
          simp [m₁, mulMem]
        · by_cases h6 : r = 6
          · subst r
            simp [m₁, mulMem, he, Nat.mul_add]
          · simp [m₁, mulMem, h6, h7]
      rw [hmem] at hsub
      refine ⟨by simpa [mulMem] using hjB, mulMem m (j-1), 2, le_rfl,
        hadd'.seq hsub, by simpa [mulMem] using hz, ⟨j-1, by omega, rfl⟩, ?_⟩
      simpa [mulMem] using (show j - 1 < j by omega))
    (m 5) (mulMem m (m 5)) ⟨m 5, le_rfl, rfl⟩ (by simp [mulMem])
  obtain ⟨j, _, rfl⟩ := hout
  have hj : j = 0 := by simpa [mulMem] using hdone
  subst j
  have hex := h1.seq (h2'.seq hrun)
  exact ⟨1 + (1 + t), by omega, hex⟩

open RAMLib in
private def copyWord : Stmt :=
  .seq (.add 5 4 9) (.seq (.load 6 5) (.seq (.add 7 5 8) (.seq (.store 7 6) (.dec 3 4))))

open RAMLib in
private def relocateInput : Stmt :=
  .seq (.const 2 0) (.seq (.const 3 1) (.seq (.const 8 48) (.seq (.const 9 15)
    (.seq (.mov 2 4 0) (.whileNz 2 4 copyWord)))))

private def relocatedPrefix (x : List ℕ) (m : ℕ → ℕ) : Prop :=
  m 0 = x.length ∧ m 2 = 0 ∧ m 3 = 1 ∧ m 8 = 48 ∧ m 9 = 15 ∧ m 4 ≤ x.length ∧
  (∀ i < m 4, m (16 + i) = x.getD i 0) ∧
  (∀ i, m 4 ≤ i → i < x.length → m (64 + i) = x.getD i 0) ∧
  ∀ a, 64 + x.length ≤ a → m a = 0

open MinrankTW RAMLib in
private theorem exec_copyWord {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} {x : List ℕ}
    (hcode : Contains P base copyWord) (hm : relocatedPrefix x m) (hnz : m 4 ≠ 0)
    (haddr : 64 + x.length ≤ B) (hword : ∀ i < x.length, x.getD i 0 ≤ B) :
    ∃ m', Exec P base copyWord.len B m m' 5 ∧ relocatedPrefix x m' ∧ m' 4 = m 4 - 1 := by
  rcases hm with ⟨hlen, hz, ho, h48, h15, hj, hunread, hread, hzero⟩
  let j := m 4 - 1
  have hjS : j + 1 = m 4 := by dsimp [j]; omega
  have hjL : j < x.length := by omega
  have he₁ : m 4 + m 9 = 16 + j := by omega
  have hv : m (16+j) = x.getD j 0 := hunread j (by omega)
  let a := Function.update m 5 (16 + j)
  let b := Function.update a 6 (x.getD j 0)
  let c := Function.update b 7 (64 + j)
  let d := Function.update c (64+j) (x.getD j 0)
  let out := Function.update d 4 j
  have e₁ : Exec P base 1 B m a 1 := by
    have h := Exec.add (B := B) (m := m) hcode.seq_left (by omega) (by omega) (by omega)
      (show m 4 ≤ B by omega) (show m 9 ≤ B by omega)
    simpa [a, he₁] using h
  have e₂ : Exec P (base+1) 1 B a b 1 := by
    have h := Exec.load (B := B) (m := a) hcode.seq_right.seq_left (by omega) (by omega)
      (by simp [a]; omega) (by simpa [a, hv, show 16 + j ≠ 5 by omega] using hword j hjL)
    simpa [Stmt.len, b, a, hv, show 16 + j ≠ 5 by omega] using h
  have e₃ : Exec P (base+1+1) 1 B b c 1 := by
    have h := Exec.add (B := B) (m := b) hcode.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
      (by simp [a, b]; omega) (by simpa [a, b] using (show m 8 ≤ B by omega))
    simpa [Stmt.len, a, b, c, h48, show 16 + j + 48 = 64 + j by omega] using h
  have e₄ : Exec P (base+1+1+1) 1 B c d 1 := by
    have h := Exec.store (B := B) (m := c) hcode.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
      (by simp [c]; omega) (by simpa [a, b, c] using hword j hjL)
    simpa [Stmt.len, d, c, b] using h
  have hs (r : ℕ) (hr : r < 5 ∨ r = 8 ∨ r = 9) : d r = m r := by
    have h64 : r ≠ 64+j := by omega
    have h5 : r ≠ 5 := by omega
    have h6 : r ≠ 6 := by omega
    have h7 : r ≠ 7 := by omega
    simp [d, c, b, a, h64, h5, h6, h7]
  have e₅ : Exec P (base+1+1+1+1) 1 B d out 1 := by
    have h := Exec.dec (B := B) (m := d) hcode.seq_right.seq_right.seq_right.seq_right
      (by omega) (by omega) (by omega) (by rw [hs 3 (by omega), ho]) (by rw [hs 4 (by omega)]; omega)
    simpa [Stmt.len, out, j, hs 4 (by omega)] using h
  have hframe (r : ℕ) (hr : 16 ≤ r) (hne : r ≠ 64 + j) : out r = m r := by
    simp [out, d, c, b, a, hne, show r ≠ 4 by omega, show r ≠ 5 by omega,
      show r ≠ 6 by omega, show r ≠ 7 by omega]
  have h4 : out 4 = j := by simp [out]
  refine ⟨out, e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))), ?_, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [h4]; omega, ?_, ?_, ?_⟩
  · simpa [out, hs 0 (by omega)] using hlen
  · simpa [out, hs 2 (by omega)] using hz
  · simpa [out, hs 3 (by omega)] using ho
  · simpa [out, hs 8 (by omega)] using h48
  · simpa [out, hs 9 (by omega)] using h15
  · intro i hi
    rw [h4] at hi
    rw [hframe _ (by omega) (by omega)]
    exact hunread i (by omega)
  · intro i hi hiL
    rw [h4] at hi
    by_cases he : i = j
    · subst i
      simp [out, d, show 64 + j ≠ 4 by omega]
    · rw [hframe _ (by omega) (by omega)]
      exact hread i (by omega) hiL
  · intro r hr
    rw [hframe _ (by omega) (by omega)]
    exact hzero r hr

open MinrankTW RAMLib in
private theorem exec_relocateInput {P : List Instr} {base B : ℕ} {x : List ℕ}
    (hcode : Contains P base relocateInput) (hbase : base + relocateInput.len ≤ B)
    (haddr : 64 + x.length ≤ B) (hword : ∀ i < x.length, x.getD i 0 ≤ B) :
    ∃ m t, t ≤ 7 * x.length + 6 ∧
      Exec P base relocateInput.len B (initialMemory x) m t ∧ relocatedPrefix x m ∧ m 4 = 0 := by
  let m₀ := initialMemory x
  let m₂ := Function.update m₀ 2 0
  let m₃ := Function.update m₂ 3 1
  let m₈ := Function.update m₃ 8 48
  let m₉ := Function.update m₈ 9 15
  let m₄ := Function.update m₉ 4 x.length
  have h1 := Exec.const (B := B) (m := m₀) hcode.seq_left (by omega) (Nat.zero_le B)
  have h2 := Exec.const (B := B) (m := m₂) hcode.seq_right.seq_left (by omega) (by omega)
  have h3 := Exec.const (B := B) (m := m₃) hcode.seq_right.seq_right.seq_left (by omega) (by omega)
  have h4 := Exec.const (B := B) (m := m₈) hcode.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  have h5 : Exec P (base+1+1+1+1) 1 B m₉ m₄ 1 := by
    have hm9_2 : m₉ 2 = 0 := by simp [m₉, m₈, m₃, m₂]
    have hm9_0 : m₉ 0 = x.length := by simp [m₉, m₈, m₃, m₂, m₀, initialMemory]
    have hh := Exec.mov (B := B) (m := m₉) hcode.seq_right.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) hm9_2 (by rw [hm9_0]; omega)
    simpa [Stmt.len, m₄, hm9_0] using hh
  have hb (a : ℕ) (ha : 16 ≤ a) : m₄ a = x.getD (a - 16) 0 := by
    simp [m₄, m₉, m₈, m₃, m₂, m₀, initialMemory, ha, show a ≠ 0 by omega,
      show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega,
      show a ≠ 8 by omega, show a ≠ 9 by omega]
  have hm : relocatedPrefix x m₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp [m₄], ?_, ?_, ?_⟩
    · simp [m₄, m₉, m₈, m₃, m₂, m₀, initialMemory]
    · simp [m₄, m₉, m₈, m₃, m₂]
    · simp [m₄, m₉, m₈, m₃]
    · simp [m₄, m₉, m₈]
    · simp [m₄, m₉]
    · intro i _
      rw [hb _ (by omega), Nat.add_sub_cancel_left]
    · intro i hi hi'
      simp [m₄] at hi
      omega
    · intro a ha
      rw [hb _ (by omega)]
      exact List.getD_eq_default x 0 (by omega)
  have hWhile : Contains P (base + 5) (.whileNz 2 4 copyWord) := by
    exact hcode.seq_right.seq_right.seq_right.seq_right.seq_right
  have haddr' : base + 5 + 2 + copyWord.len ≤ B := by
    simp only [relocateInput, Stmt.len, Stmt.mov] at hbase
    omega
  obtain ⟨m, t, ht, hrun, hinv, hz⟩ := Exec.whileNz_ind hWhile (by omega) (by omega) haddr'
    (relocatedPrefix x) (fun m => m 4) 5
    (by
      intro s h hnz
      obtain ⟨s', he, hp, hi⟩ := exec_copyWord hWhile.whileNz_body h hnz haddr hword
      exact ⟨le_trans h.2.2.2.2.2.1 (by omega), s', 5, le_rfl, he, hp.2.1, hp, by omega⟩)
    x.length m₄ hm (by simp [m₄])
  have hex := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq hrun))))
  exact ⟨m, _, by omega, hex, hinv, hz⟩

private theorem inputWord_le {x : List ℕ} {i : ℕ} (hi : i < x.length) :
    x.getD i 0 ≤ 2 ^ inputCost x := by
  let entry (j : ℕ) := 1 + MinrankTW.logLen (16+j) + MinrankTW.logLen (x.getD j 0)
  have hm : entry i ∈ (List.range x.length).map entry :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hsum := List.single_le_sum (fun a _ => Nat.zero_le a) _ hm
  have hsize : (x.getD i 0).size ≤ inputCost x := by
    change entry i ≤ (List.map entry (List.range x.length)).sum at hsum
    change (x.getD i 0).size ≤ 1 + MinrankTW.logLen x.length + ((List.range x.length).map entry).sum
    have hentry : (x.getD i 0).size ≤ entry i := by dsimp [entry, MinrankTW.logLen]; omega
    omega
  exact le_trans (Nat.lt_size_self _).le (Nat.pow_le_pow_right (by decide) hsize)

private theorem inputLength_le (x : List ℕ) : x.length ≤ inputCost x := by
  let entry (j : ℕ) := 1 + MinrankTW.logLen (16+j) + MinrankTW.logLen (x.getD j 0)
  have h (l : List ℕ) : l.length ≤ (l.map entry).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 1 ≤ entry j := by dsimp [entry]; omega
      omega
  have hsum := h (List.range x.length)
  simp only [List.length_range] at hsum
  unfold inputCost
  exact le_trans hsum (Nat.le_add_left ..)

private theorem widthFactor_one_le (k : ℕ) (w : ℤ) : 1 ≤ widthFactor k w := by
  exact Real.one_le_rpow (le_max_left ..) (le_max_left ..)

open MinrankTW RAMLib in
private theorem assembleRAM (s : Stmt) (c₁ c₂ : ℝ) (d e : ℕ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ (n k : ℕ) (G : GraphInput n) (L : Fin n → Finset (Fin k))
      (D : TreeData n), D.valid G →
      let x := graphCode G ++ listCode L ++ D.code
      ∃ (m : ℕ → ℕ) (t B : ℕ),
        Exec (s.compile 0 ++ [Instr.halt]) 0 s.len B (initialMemory x) m t ∧
        (t : ℝ) ≤ polynomial c₁ d x * widthFactor k D.width ∧
        (logLen B : ℝ) ≤ polynomial c₂ e x ∧
        m 1 = 1 ∧ ((m 16 = 1 ∧ listColorable G L) ∨ (m 16 = 0 ∧ ¬listColorable G L))) :
    ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧ deterministic A ∧
      ∀ (n k : ℕ) (G : GraphInput n) (L : Fin n → Finset (Fin k))
        (D : TreeData n), D.valid G →
        let x := graphCode G ++ listCode L ++ D.code
        runWithin A x (polynomial C d x * widthFactor k D.width)
          (answers (listColorable G L)) := by
  refine ⟨(s.compile 0 ++ [Instr.halt]).map Sum.inl, 12 + 8*c₁*c₂, d+e+1, by positivity, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨j, rfl⟩
  · intro n k G L D hD x
    obtain ⟨m, t, B, hr, ht, hB, ho⟩ := h n k G L D hD
    have hex := runWithin_of_haltsWithin (haltsWithin_of_exec hr ho)
    rcases hex with ⟨u, hh, hu, hq⟩
    refine ⟨u, hh, hu.trans ?_, hq⟩
    let W := widthFactor k D.width
    let N : ℝ := (inputCost x : ℝ) + 1
    have hW : 1 ≤ W := widthFactor_one_le _ _
    have hN : 1 ≤ N := by dsimp [N]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hNN := pow_le_pow_right₀ hN (show 1 ≤ d+e+1 by omega)
    rw [pow_one] at hNN
    have hn : N * W ≤ N ^ (d+e+1) * W := by gcongr
    have hIn : (inputCost x : ℝ)+11 ≤ 12 * N ^ (d+e+1) * W := by
      calc
        _ ≤ 12 * N := by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) (inputCost x)]
        _ ≤ 12 * (N*W) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) hW) (by norm_num)
        _ ≤ 12 * (N^(d+e+1)*W) := by gcongr
        _ = _ := by ring
    have htime : (t : ℝ) * (8 * logLen B) ≤ 8*c₁*c₂ * N^(d+e+1) * W := by
      simp only [polynomial, Nat.cast_add, Nat.cast_one] at ht hB
      change (t : ℝ) ≤ c₁ * N^d * W at ht
      change (logLen B : ℝ) ≤ c₂ * N^e at hB
      calc
        _ ≤ (c₁ * N^d * W) * (8 * (c₂ * N^e)) := by gcongr
        _ = 8*c₁*c₂ * N^(d+e) * W := by rw [pow_add]; ring
        _ ≤ _ := by
          have hp := pow_le_pow_right₀ hN (Nat.le_succ (d+e))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by linarith)
    push_cast
    simp only [polynomial, Nat.cast_add, Nat.cast_one]
    change _ ≤ (12 + 8*c₁*c₂) * N^(d+e+1) * W
    nlinarith only [hIn, htime]

private def markAddresses (a : Array Bool) (l : List ℕ) : Array Bool :=
  l.foldl (fun xs idx => xs.setIfInBounds idx true) a

private theorem markAddresses_size (a : Array Bool) (l : List ℕ) :
    (markAddresses a l).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    change (markAddresses (a.setIfInBounds i true) l).size = a.size
    rw [ih, Array.size_setIfInBounds]

private theorem markAddresses_spec (a : Array Bool) (l : List ℕ) {j : ℕ}
    (hj : j < a.size) : (markAddresses a l)[j]? = some true ↔ a[j]? = some true ∨ j ∈ l := by
  induction l generalizing a with
  | nil => simp [markAddresses]
  | cons i l ih =>
    change (markAddresses (a.setIfInBounds i true) l)[j]? = some true ↔ _
    rw [ih _ (by simpa)]
    by_cases h : i = j
    · subst i
      simp [Array.getElem?_setIfInBounds_self_of_lt hj]
    · rw [Array.getElem?_setIfInBounds_ne h]
      simp [Ne.symm h]

private def makeSeparatorBitmap {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} (a : ℕ) (P : List (BagState L X)) : Array Bool :=
  markAddresses (Array.replicate (a^(X ∩ Y).card) false)
    (P.map (fun f => stateAddress (X := X ∩ Y) a (restrictState Finset.inter_subset_left f)))

private theorem separatorBitmap_spec {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} {a : ℕ} (ha : 1 ≤ a)
    (hb : ∀ v ∈ X ∩ Y, (L v).card ≤ a)
    (P : List (BagState L X)) (g : BagState L Y) :
    (makeSeparatorBitmap (Y := Y) a P)[stateAddress (X := X ∩ Y) a (restrictState Finset.inter_subset_right g)]? = some true ↔
    ∃ f ∈ P, agree f g := by
  let g' : BagState L (X ∩ Y) := restrictState Finset.inter_subset_right g
  have hj : stateAddress a g' < (Array.replicate (a^(X ∩ Y).card) false).size := by
    simpa using stateAddress_lt ha hb g'
  unfold makeSeparatorBitmap
  rw [markAddresses_spec _ _ hj]
  simp only [Array.getElem?_replicate, Array.size_replicate] at hj ⊢
  simp only [if_pos hj, Bool.false_eq_true, Option.some.injEq, false_or,
    List.mem_map, agree_iff_restrict, (stateAddress_injective ha hb).eq_iff]
  rfl

private theorem separatorBitmap_size {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} (a : ℕ) (P : List (BagState L X)) :
    (makeSeparatorBitmap (Y := Y) a P).size = a^(X ∩ Y).card := by
  simp [makeSeparatorBitmap, markAddresses_size]

private def graphMatrix {n : ℕ} (G : GraphInput n) : List ℕ :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => if G.graph.Adj u v then 1 else 0

private theorem graphMatrix_length {n : ℕ} (G : GraphInput n) : (graphMatrix G).length = n*n := by
  simp [graphMatrix]

private def inputRows {n k : ℕ} (L : Fin n → Finset (Fin k)) : List (List ℕ) :=
  (List.finRange n).map fun v => ((L v).sort (· ≤ ·)).map Fin.val

private def bagRows {n : ℕ} (D : TreeData n) : List (List ℕ) :=
  (List.finRange D.count).map fun i => ((D.bag i).sort (· ≤ ·)).map Fin.val

private def rowCode (rows : List (List ℕ)) : List ℕ :=
  rows.flatMap fun row => row.length :: row

private theorem listCode_rows {n k : ℕ} (L : Fin n → Finset (Fin k)) :
    listCode L = k :: rowCode (inputRows L) := by
  simp [listCode, rowCode, inputRows, List.flatMap_map]

private theorem treeCode_rows {n : ℕ} (D : TreeData n) :
    D.code = graphCode D.tree ++ rowCode (bagRows D) := by
  simp [TreeData.code, rowCode, bagRows, List.flatMap_map, vertexSetCode]

private def scanRows : ℕ → List ℕ → List (List ℕ) × List ℕ
  | 0, words => ([], words)
  | _ + 1, [] => ([], [])
  | r + 1, len :: words =>
    let (rows, rest) := scanRows r (words.drop len)
    (words.take len :: rows, rest)

private theorem scanRows_code (rows : List (List ℕ)) (suffix : List ℕ) :
    scanRows rows.length (rowCode rows ++ suffix) = (rows, suffix) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change scanRows (rows.length + 1) (row.length :: (row ++ rowCode rows) ++ suffix) = _
    rw [List.cons_append, List.append_assoc]
    simp [scanRows, ih]

private def readMatrix (words : List ℕ) : ℕ × List ℕ × List ℕ :=
  let n := words.headD 0
  (n, words.tail.take (n*n), words.tail.drop (n*n))

private theorem readMatrix_code {n : ℕ} (G : GraphInput n) (suffix : List ℕ) :
    readMatrix (graphCode G ++ suffix) = (n, graphMatrix G, suffix) := by
  change readMatrix ((n :: graphMatrix G) ++ suffix) = _
  simp [readMatrix, ← graphMatrix_length G]

private structure DPInput where
  vertexCount : ℕ
  palette : ℕ
  adjacency : List ℕ
  allowed : List (List ℕ)
  bagCount : ℕ
  treeAdjacency : List ℕ
  bags : List (List ℕ)

private def readInstance (words : List ℕ) : DPInput :=
  let (n, matrix, words) := readMatrix words
  let k := words.headD 0
  let (allowed, words) := scanRows n words.tail
  let (b, treeMatrix, words) := readMatrix words
  ⟨n, k, matrix, allowed, b, treeMatrix, (scanRows b words).1⟩

private theorem readInstance_code {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : readInstance (graphCode G ++ listCode L ++ D.code) =
    ⟨n, k, graphMatrix G, inputRows L, D.count, graphMatrix D.tree, bagRows D⟩ := by
  have hn : (inputRows L).length = n := by simp [inputRows]
  have hb : (bagRows D).length = D.count := by simp [bagRows]
  simp only [readInstance, List.append_assoc, readMatrix_code, listCode_rows, List.cons_append,
    List.headD_cons, List.tail_cons, ← hn, scanRows_code, treeCode_rows, readMatrix_code, ← hb]
  rw [← List.append_nil (rowCode (bagRows D)), scanRows_code]

open RAMLib in
private def pointerBody : Stmt :=
  .seq (.load 14 10) (.seq (.store 12 10) (.seq (.add 10 10 14) (.seq (.inc 3 10)
    (.seq (.inc 3 12) (.seq (.sub 15 14 13) (.seq (.add 13 13 15) (.dec 3 11)))))))

private structure PointerBodyPost (inMem outMem : ℕ → ℕ) : Prop where
  src : outMem 10 = inMem 10 + inMem (inMem 10) + 1
  count : outMem 11 = inMem 11 - 1
  dst : outMem 12 = inMem 12 + 1
  maxLen : outMem 13 = max (inMem 13) (inMem (inMem 10))
  stored : outMem (inMem 12) = inMem 10
  frame : ∀ a, (a < 10 ∨ 16 ≤ a) → a ≠ inMem 12 → outMem a = inMem a

open MinrankTW RAMLib in
private theorem exec_pointerBody {P : List Instr} {base B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base pointerBody) (hB : 16 ≤ B) (hOne : m 3 = 1)
    (hSrc : m 10 + m (m 10) + 1 ≤ B) (hCount : m 11 ≤ B)
    (hDst : m 12 + 1 ≤ B) (hDstLow : 16 ≤ m 12) (hMax : m 13 ≤ B) :
    ∃ out, Exec P base pointerBody.len B m out 8 ∧ PointerBodyPost m out := by
  let src := m 10
  let dst := m 12
  let len := m src
  let a := Function.update m 14 len
  let b := Function.update a dst src
  let c := Function.update b 10 (src + len)
  let d := Function.update c 10 (src + len + 1)
  let e := Function.update d 12 (dst + 1)
  let f := Function.update e 15 (len - m 13)
  let g := Function.update f 13 (max (m 13) len)
  let out := Function.update g 11 (m 11 - 1)
  change src + len + 1 ≤ B at hSrc
  have hsrc : src ≤ B := by omega
  have hlen : len ≤ B := by omega
  have hdst : dst ≤ B := by change dst + 1 ≤ B at hDst; omega
  have hd' (i : ℕ) (hi : i < 16) : i ≠ dst := by change 16 ≤ dst at hDstLow; omega
  have ex1 : Exec P base 1 B m a 1 :=
    Exec.load hc.seq_left (by omega) (by omega) hsrc hlen
  have ex2 : Exec P (base + 1) 1 B a b 1 := by
    have h := Exec.store (B := B) (m := a) hc.seq_right.seq_left (by omega) (by omega)
      (by simpa [a, dst] using hdst) (by simpa [a, src] using hsrc)
    simpa [Stmt.len, Stmt.inc, a, b, src, dst] using h
  have ex3 : Exec P (base + 2) 1 B b c 1 := by
    have h := Exec.add (B := B) (m := b) hc.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by simpa [b, a, src, hd' 10 (by omega)] using hsrc)
      (by simpa [b, a, hd' 14 (by omega)] using hlen)
    simpa [Stmt.len, Stmt.inc, a, b, c, src, hd' 10 (by omega), hd' 14 (by omega), Nat.add_assoc] using h
  have ex4 : Exec P (base + 3) 1 B c d 1 := by
    have h := Exec.inc (B := B) (m := c) hc.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega)
      (by simpa [c, b, a, hd' 3 (by omega)] using hOne) (by simp [c]; omega)
    simpa [Stmt.len, Stmt.inc, d, c, Nat.add_assoc] using h
  have ex5 : Exec P (base + 4) 1 B d e 1 := by
    have h := Exec.inc (B := B) (m := d) hc.seq_right.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by simpa [d, c, b, a, hd' 3 (by omega)] using hOne)
      (by simpa [d, c, b, a, hd' 12 (by omega), dst] using hdst)
    simpa [Stmt.len, Stmt.inc, e, d, c, b, a, hd' 12 (by omega), dst, Nat.add_assoc] using h
  have ex6 : Exec P (base + 5) 1 B e f 1 := by
    have h := Exec.sub (B := B) (m := e)
      hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by simpa [e, d, c, b, a, hd' 14 (by omega)] using hlen)
      (by simpa [e, d, c, b, a, hd' 13 (by omega)] using hMax)
    simpa [Stmt.len, Stmt.inc, f, e, d, c, b, a, hd' 14 (by omega), hd' 13 (by omega), Nat.add_assoc] using h
  have ex7 : Exec P (base + 6) 1 B f g 1 := by
    have h := Exec.add (B := B) (m := f)
      hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega)
      (by simpa [f, e, d, c, b, a, hd' 13 (by omega)] using hMax)
      (by simpa [f] using (Nat.sub_le len (m 13)).trans hlen)
    have hm : m 13 + (len - m 13) = max (m 13) len := by omega
    simpa [Stmt.len, Stmt.inc, g, f, e, d, c, b, a, hd' 13 (by omega), hm, Nat.add_assoc] using h
  have ex8 : Exec P (base + 7) 1 B g out 1 := by
    have h := Exec.dec (B := B) (m := g)
      hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
      (by omega) (by omega) (by omega) (by simpa [g, f, e, d, c, b, a, hd' 3 (by omega)] using hOne)
      (by simpa [g, f, e, d, c, b, a, hd' 11 (by omega)] using hCount)
    simpa [Stmt.len, Stmt.inc, out, g, f, e, d, c, b, a, hd' 11 (by omega), Nat.add_assoc] using h
  have ex := ex1.seq (ex2.seq (ex3.seq (ex4.seq (ex5.seq (ex6.seq (ex7.seq ex8))))))
  refine ⟨out, by simpa [pointerBody, Stmt.len, Stmt.inc, Stmt.dec, Nat.add_assoc] using ex, ?_⟩
  constructor
  · simp [out, g, f, e, d, src, len]
  · simp [out]
  · simp [out, g, f, e, dst]
  · simp [out, g, len, src]
  · have hdNe (i : ℕ) (hi : i < 16) : dst ≠ i := (hd' i hi).symm
    change out dst = src
    simp [out, g, f, e, d, c, b, hdNe]
  · intro i hi hne
    simp [out, g, f, e, d, c, b, a, dst, hne, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega]

private def readSlice (m : ℕ → ℕ) (src : ℕ) (words : List ℕ) : Prop :=
  ∀ i < words.length, m (src+i) = words.getD i 0

private def rowPointers (src : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | row :: rows => src :: rowPointers (src+row.length+1) rows

open RAMLib in
private def pointerLoop : Stmt := .whileNz 2 11 pointerBody

private structure PointerPost (rows : List (List ℕ)) (initial out : ℕ → ℕ) : Prop where
  src : out 10 = initial 10 + (rowCode rows).length
  count : out 11 = 0
  dst : out 12 = initial 12 + rows.length
  maxLen : out 13 = rows.foldl (fun a row => max a row.length) (initial 13)
  table : readSlice out (initial 12) (rowPointers (initial 10) rows)
  frame : ∀ a, (a < 10 ∨ 16 ≤ a) → (a < initial 12 ∨ initial 12 + rows.length ≤ a) → out a = initial a

private theorem rowPointers_length (src : ℕ) (rows : List (List ℕ)) :
    (rowPointers src rows).length = rows.length := by
  induction rows generalizing src with
  | nil => rfl
  | cons row rows ih => simp [rowPointers, ih]

private theorem rowCode_cons (row : List ℕ) (rows : List (List ℕ)) :
    rowCode (row :: rows) = (row.length :: row) ++ rowCode rows := by
  rfl

open MinrankTW RAMLib in
private theorem exec_pointerLoop {P : List Instr} {base B : ℕ}
    (hc : Contains P base pointerLoop) (hB : 16 ≤ B) (hcodeBound : base + pointerLoop.len ≤ B)
    (rows : List (List ℕ)) (m : ℕ → ℕ) (hz : m 2 = 0) (ho : m 3 = 1)
    (hcnt : m 11 = rows.length) (hsrc : 16 ≤ m 10)
    (hdisj : m 10 + (rowCode rows).length ≤ m 12) (hcap : m 12 + rows.length ≤ B)
    (hmax : m 13 ≤ B) (hread : readSlice m (m 10) (rowCode rows)) :
    ∃ out, Exec P base pointerLoop.len B m out (10*rows.length+1) ∧ PointerPost rows m out := by
  have hpc : base + 2 + pointerBody.len ≤ B := by
    exact hcodeBound
  induction rows generalizing m with
  | nil =>
    refine ⟨m, ?_, ?_⟩
    · simpa [pointerLoop] using Exec.whileNz_exit hc (by omega) hpc (by simpa using hcnt)
    · exact ⟨by simp [rowCode], by simpa using hcnt, by simp, rfl,
        fun _ hi => by simp [rowPointers] at hi, fun _ _ _ => rfl⟩
  | cons row rows ih =>
    have hHead : m (m 10) = row.length := by
      simpa [rowCode_cons] using hread 0 (by rw [rowCode_cons]; simp)
    have hSize : (rowCode (row :: rows)).length = row.length + 1 + (rowCode rows).length := by
      simp [rowCode_cons]; omega
    have hDstLow : 16 ≤ m 12 := by omega
    obtain ⟨mid, he, post⟩ := exec_pointerBody hc.whileNz_body hB ho
      (by rw [hHead]; omega) (by simp at hcnt hcap; omega) (by simp at hcap; omega) hDstLow hmax
    have hs : mid 10 = m 10 + row.length + 1 := by rw [post.src, hHead]
    have hn : mid 11 = rows.length := by rw [post.count, hcnt]; simp
    have hr : readSlice mid (mid 10) (rowCode rows) := by
      intro i hi
      rw [hs, post.frame _ (by omega) (by omega), show m 10 + row.length + 1 + i = m 10 + (row.length + 1 + i) by omega]
      have old := hread (row.length + 1 + i) (by omega)
      rw [old, rowCode_cons, List.getD_append_right _ _ _ _ (by simp)]
      simp
    obtain ⟨out, he', post'⟩ := ih mid
      (by rw [post.frame 2 (by omega) (by omega), hz])
      (by rw [post.frame 3 (by omega) (by omega), ho]) hn (by omega)
      (by rw [post.dst]; omega) (by rw [post.dst]; simp at hcap; omega)
      (by rw [post.maxLen, hHead]; exact max_le hmax (by omega)) hr
    have ht : 1 + 8 + 1 + (10 * rows.length + 1) = 10 * (row :: rows).length + 1 := by simp; omega
    refine ⟨out, ?_, ?_⟩
    · rw [← ht]
      exact Exec.whileNz_step hc (by omega) (by omega) hpc (by simp [hcnt]) (by simp at hcnt hcap; omega)
        (by rw [post.frame 2 (by omega) (by omega), hz]) he he'
    · constructor
      · rw [post'.src, hs, hSize]; omega
      · exact post'.count
      · rw [post'.dst, post.dst]; simp; omega
      · rw [post'.maxLen, post.maxLen, hHead]; rfl
      · intro i hi
        cases i with
        | zero =>
          simpa [rowPointers] using (post'.frame (m 12) (by omega) (Or.inl (by rw [post.dst]; omega))).trans post.stored
        | succ i =>
          simp only [rowPointers_length, List.length_cons] at hi
          have eq := post'.table i (by rw [rowPointers_length]; omega)
          simpa [rowPointers, hs, post.dst, Nat.add_assoc, Nat.add_comm 1 i] using eq
      · intro a ha hOutside
        have houtside' : a < mid 12 ∨ mid 12 + rows.length ≤ a := by
          rw [post.dst]
          simp only [List.length_cons] at hOutside
          omega
        rw [post'.frame a ha houtside', post.frame a ha (by simp at hOutside; omega)]

/-- The straight-line instructions used by the decoder and table loops. -/
private inductive Basic where
  | const (r v : ℕ)
  | add (r a b : ℕ)
  | sub (r a b : ℕ)
  | load (r a : ℕ)
  | store (a r : ℕ)
  | half (r a : ℕ)

open RAMLib in
private def Basic.stmt : Basic → Stmt
  | .const r v => .const r v
  | .add r a b => .add r a b
  | .sub r a b => .sub r a b
  | .load r a => .load r a
  | .store a r => .store a r
  | .half r a => .half r a

private def Basic.effect (m : ℕ → ℕ) : Basic → ℕ → ℕ
  | .const r v => Function.update m r v
  | .add r a b => Function.update m r (m a + m b)
  | .sub r a b => Function.update m r (m a - m b)
  | .load r a => Function.update m r (m (m a))
  | .store a r => Function.update m (m a) (m r)
  | .half r a => Function.update m r (m a / 2)

private def Basic.safe (m : ℕ → ℕ) (B : ℕ) : Basic → Prop
  | .const r v => r ≤ B ∧ v ≤ B
  | .add r a b | .sub r a b => r ≤ B ∧ a ≤ B ∧ b ≤ B ∧ m a ≤ B ∧ m b ≤ B
  | .load r a => r ≤ B ∧ a ≤ B ∧ m a ≤ B ∧ m (m a) ≤ B
  | .store a r => a ≤ B ∧ r ≤ B ∧ m a ≤ B ∧ m r ≤ B
  | .half r a => r ≤ B ∧ a ≤ B ∧ m a ≤ B

open RAMLib in
private def linearCode : List Basic → Stmt
  | [] => .nop
  | b :: bs => .seq b.stmt (linearCode bs)

open RAMLib in
private theorem basic_len (b : Basic) : b.stmt.len = 1 := by cases b <;> rfl

open RAMLib in
private theorem linearCode_len (bs : List Basic) : (linearCode bs).len = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [linearCode, Stmt.len, basic_len, ih, Nat.add_comm]

private def linearSafe (B : ℕ) (m : ℕ → ℕ) : List Basic → Prop
  | [] => True
  | b :: bs => b.safe m B ∧ linearSafe B (b.effect m) bs

open MinrankTW RAMLib in
private theorem exec_basic {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} (b : Basic)
    (hc : Contains P base b.stmt) (hs : b.safe m B) :
    Exec P base b.stmt.len B m (b.effect m) 1 := by
  cases b with
  | const r v => exact Exec.const hc hs.1 hs.2
  | add r a b => exact Exec.add hc hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  | sub r a b => exact Exec.sub hc hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  | load r a => exact Exec.load hc hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  | store a r => exact Exec.store hc hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  | half r a => exact Exec.half hc hs.1 hs.2.1 hs.2.2

open MinrankTW RAMLib in
private theorem exec_linear {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} (bs : List Basic)
    (hc : Contains P base (linearCode bs)) (hs : linearSafe B m bs) :
    Exec P base (linearCode bs).len B m (bs.foldl Basic.effect m) bs.length := by
  induction bs generalizing base m with
  | nil => exact Exec.nop
  | cons b bs ih =>
    have h := (exec_basic b hc.seq_left hs.1).seq (ih hc.seq_right hs.2)
    simpa [linearCode, Stmt.len, Nat.add_comm] using h

private def instanceWords {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : List ℕ := graphCode G ++ listCode L ++ D.code

private def listStart {n : ℕ} (_ : GraphInput n) : ℕ := 66 + n * n

private def treeStart {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) : ℕ :=
  listStart G + (rowCode (inputRows L)).length

private def bagStart {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : ℕ := treeStart G L + 1 + D.count * D.count

private theorem instanceWords_chunks {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : instanceWords G L D =
      (graphCode G ++ [k]) ++ rowCode (inputRows L) ++ graphCode D.tree ++ rowCode (bagRows D) := by
  simp [instanceWords, listCode_rows, treeCode_rows, List.append_assoc]

private theorem graphCode_length {n : ℕ} (G : GraphInput n) : (graphCode G).length = 1 + n*n := by
  change (n :: graphMatrix G).length = _
  simp [graphMatrix_length, Nat.add_comm]

private theorem instanceWords_length {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) : 64 + (instanceWords G L D).length = bagStart G L D + (rowCode (bagRows D)).length := by
  rw [instanceWords_chunks]
  simp only [List.length_append, List.length_singleton, graphCode_length, listStart, treeStart, bagStart]
  omega

private theorem relocated_slice {m : ℕ → ℕ} {x pre words post : List ℕ}
    (hx : x = pre ++ words ++ post) (hm : relocatedPrefix x m) (hdone : m 4 = 0) :
    readSlice m (64 + pre.length) words := by
  have hread := hm.2.2.2.2.2.2.2.1
  intro i hi
  rw [Nat.add_assoc, hread _ (by omega) (by simp [hx]; omega), hx, List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  exact List.getD_append _ _ _ _ hi

open RAMLib in
private def graphSetup : List Basic :=
  [.add 16 64 2, .add 4 16 2, .add 5 16 2, .const 17 65, .const 12 64,
    .add 12 12 0, .add 18 12 2, .const 13 1]

private def afterGraphSquare : List Basic :=
  [.const 10 66, .add 10 10 6, .add 11 16 2]

private def treeSetup : List Basic :=
  [.add 19 13 2, .load 20 10, .add 21 10 3, .add 4 20 2, .add 5 20 2,
    .add 22 12 2, .const 13 0]

private def afterTreeSquare : List Basic :=
  [.add 10 21 6, .add 11 20 2]

private def decodeFinish : List Basic :=
  [.add 23 13 2, .add 24 12 2]

open RAMLib in
private def graphDecoder : Stmt :=
  .seq (linearCode graphSetup) (.seq mulSmall (linearCode afterGraphSquare))

private structure ReadyForLists (n len : ℕ) (old m : ℕ → ℕ) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 10 = 66 + n*n
  count : m 11 = n
  dst : m 12 = 64+len
  maxLen : m 13 = 1
  nReg : m 16 = n
  graphStart : m 17 = 65
  allowedTable : m 18 = 64+len
  frame : ∀ i, 64 ≤ i → m i = old i

set_option maxHeartbeats 800000 in
open MinrankTW RAMLib in
private theorem exec_graphDecoder {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} {n len : ℕ}
    (hc : Contains P base graphDecoder) (hcode : base + graphDecoder.len ≤ B)
    (hz : m 2 = 0) (ho : m 3 = 1) (hLen : m 0 = len) (hn : m 64 = n)
    (hN : n ≤ len) (hSq : n*n+2 ≤ len + 2) (hB : 66+len ≤ B) :
    ∃ m' t, Exec P base graphDecoder.len B m m' t ∧ t ≤ 4*n+14 ∧ ReadyForLists n len m m' := by
  let a := graphSetup.foldl Basic.effect m
  have safeA : linearSafe B m graphSetup := by
    simp [linearSafe, graphSetup, Basic.safe, Basic.effect, hz, hn, hLen] <;> omega
  have ha := exec_linear graphSetup hc.seq_left safeA
  have getA4 : a 4 = n := by simp [a, graphSetup, Basic.effect, hn, hz]
  have getA5 : a 5 = n := by simp [a, graphSetup, Basic.effect, hn, hz]
  have getA2 : a 2 = 0 := by simp [a, graphSetup, Basic.effect, hz]
  have getA3 : a 3 = 1 := by simp [a, graphSetup, Basic.effect, ho]
  obtain ⟨tm, htm, hm⟩ := exec_mulSmall (base := base + (linearCode graphSetup).len) (B := B) (m := a) hc.seq_right.seq_left getA2 getA3
    (by change base + ((linearCode graphSetup).len + (mulSmall.len + (linearCode afterGraphSquare).len)) ≤ B at hcode
        omega) (by omega) (by rw [getA4]; omega) (by rw [getA5]; omega) (by rw [getA4, getA5]; omega)
  let b := mulMem a 0
  have getB6 : b 6 = n*n := by simp [b, mulMem, getA4, getA5]
  have getB16 : b 16 = n := by simp [b, mulMem, a, graphSetup, Basic.effect, hz, hn]
  have getB2 : b 2 = 0 := by simp [b, mulMem, getA2]
  let c := afterGraphSquare.foldl Basic.effect b
  have safeC : linearSafe B b afterGraphSquare := by
    simp [linearSafe, afterGraphSquare, Basic.safe, Basic.effect, getB6, getB16, getB2] <;> omega
  have hC := exec_linear afterGraphSquare hc.seq_right.seq_right safeC
  have he := ha.seq (hm.seq hC)
  refine ⟨c, _, he, ?_, ?_⟩
  · norm_num [graphSetup, afterGraphSquare] at ⊢
    omega
  · constructor
    · simp [c, afterGraphSquare, Basic.effect, getB2]
    · simpa [c, afterGraphSquare, Basic.effect, b, mulMem] using getA3
    · simp [c, afterGraphSquare, Basic.effect, getB6]
    · simp [c, afterGraphSquare, Basic.effect, getB2, getB16]
    · simp [c, afterGraphSquare, Basic.effect, b, mulMem, a, graphSetup, hLen]
    · simp [c, afterGraphSquare, Basic.effect, b, mulMem, a, graphSetup]
    · simpa [c, afterGraphSquare, Basic.effect] using getB16
    · simp [c, afterGraphSquare, Basic.effect, b, mulMem, a, graphSetup]
    · simp [c, afterGraphSquare, Basic.effect, b, mulMem, a, graphSetup, hLen, hz]
    · intro i hi
      simp [c, afterGraphSquare, Basic.effect, b, mulMem, a, graphSetup, show i ≠ 4 by omega,
        show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega, show i ≠ 10 by omega,
        show i ≠ 11 by omega, show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 16 by omega,
        show i ≠ 17 by omega, show i ≠ 18 by omega]

open RAMLib in
private def treeDecoder : Stmt :=
  .seq (linearCode treeSetup) (.seq mulSmall (linearCode afterTreeSquare))

private structure ReadyForBags (b tree allowedEnd : ℕ) (old m : ℕ → ℕ) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 10 = tree + 1 + b*b
  count : m 11 = b
  dst : m 12 = allowedEnd
  maxLen : m 13 = 0
  radix : m 19 = old 13
  bReg : m 20 = b
  treeGraphStart : m 21 = tree + 1
  bagsTable : m 22 = allowedEnd
  frame : ∀ i, (16 ≤ i ∧ i ≤ 18) ∨ 64 ≤ i → m i = old i

open MinrankTW RAMLib in
private theorem exec_treeDecoder {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} {b tree allowedEnd : ℕ}
    (hc : Contains P base treeDecoder) (hcode : base + treeDecoder.len ≤ B)
    (hz : m 2 = 0) (ho : m 3 = 1) (hSrc : m 10 = tree) (hDst : m 12 = allowedEnd)
    (hLen : m 13 ≤ B) (hb : m tree = b) (hb₀ : b ≤ B)
    (hB : 24 ≤ B) (htree : 64 ≤ tree) (hmat : tree + 1 + b*b ≤ B) (hEnd : allowedEnd ≤ B) :
    ∃ out t, Exec P base treeDecoder.len B m out t ∧ t ≤ 4*b+12 ∧ ReadyForBags b tree allowedEnd m out := by
  have hne : tree ≠ 19 := by omega
  let a := treeSetup.foldl Basic.effect m
  have safeA : linearSafe B m treeSetup := by
    simp [linearSafe, treeSetup, Basic.safe, Basic.effect, hz, ho, hSrc, hDst, hb, hLen, hne] <;> omega
  have ha := exec_linear treeSetup hc.seq_left safeA
  have a4 : a 4 = b := by simp [a, treeSetup, Basic.effect, hSrc, hz, hb, hne]
  have a5 : a 5 = b := by simp [a, treeSetup, Basic.effect, hSrc, hz, hb, hne]
  have a2 : a 2 = 0 := by simp [a, treeSetup, Basic.effect, hz]
  have a3 : a 3 = 1 := by simp [a, treeSetup, Basic.effect, ho]
  obtain ⟨tm, htm, hm⟩ := exec_mulSmall (base := base + (linearCode treeSetup).len) (B := B) (m := a) hc.seq_right.seq_left a2 a3
    (by change base + ((linearCode treeSetup).len + (mulSmall.len + (linearCode afterTreeSquare).len)) ≤ B at hcode
        omega) (by omega) (by rw [a4]; omega) (by rw [a5]; omega) (by rw [a4, a5]; omega)
  let mid := mulMem a 0
  have mid6 : mid 6 = b*b := by simp [mid, mulMem, a4, a5]
  have mid20 : mid 20 = b := by simp [mid, mulMem, a, treeSetup, Basic.effect, hz, hSrc, hb, hne]
  have mid21 : mid 21 = tree+1 := by simp [mid, mulMem, a, treeSetup, Basic.effect, hSrc, ho]
  have mid2 : mid 2 = 0 := by simp [mid, mulMem, a2]
  let out := afterTreeSquare.foldl Basic.effect mid
  have safeC : linearSafe B mid afterTreeSquare := by
    simp [linearSafe, afterTreeSquare, Basic.safe, Basic.effect, mid6, mid20, mid21, mid2] <;> omega
  have he := ha.seq (hm.seq (exec_linear afterTreeSquare hc.seq_right.seq_right safeC))
  refine ⟨out, _, he, ?_, ?_⟩
  · norm_num [treeSetup, afterTreeSquare] at ⊢
    omega
  · constructor
    · simp [out, afterTreeSquare, Basic.effect, mid2]
    · simpa [out, afterTreeSquare, Basic.effect, mid, mulMem] using a3
    · simp [out, afterTreeSquare, Basic.effect, mid6, mid21]
    · simp [out, afterTreeSquare, Basic.effect, mid20, mid2]
    · simp [out, afterTreeSquare, Basic.effect, mid, mulMem, a, treeSetup, hDst]
    · simp [out, afterTreeSquare, Basic.effect, mid, mulMem, a, treeSetup]
    · simp [out, afterTreeSquare, Basic.effect, mid, mulMem, a, treeSetup, hz]
    · simpa [out, afterTreeSquare, Basic.effect] using mid20
    · simpa [out, afterTreeSquare, Basic.effect] using mid21
    · simp [out, afterTreeSquare, Basic.effect, mid, mulMem, a, treeSetup, hDst, hz]
    · intro i hi
      simp [out, afterTreeSquare, Basic.effect, mid, mulMem, a, treeSetup, show i ≠ 4 by omega,
        show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega, show i ≠ 10 by omega,
        show i ≠ 11 by omega, show i ≠ 13 by omega, show i ≠ 19 by omega, show i ≠ 20 by omega,
        show i ≠ 21 by omega, show i ≠ 22 by omega]

open RAMLib in
private def decoder : Stmt := .seq relocateInput <| .seq graphDecoder <|
  .seq pointerLoop <| .seq treeDecoder <| .seq pointerLoop (linearCode decodeFinish)

private def rowMax (initial : ℕ) (rows : List (List ℕ)) : ℕ :=
  rows.foldl (fun a row => max a row.length) initial

private theorem rowMax_le {rows : List (List ℕ)} {initial M : ℕ}
    (h : initial ≤ M) (hs : ∀ row ∈ rows, row.length ≤ M) : rowMax initial rows ≤ M := by
  induction rows generalizing initial with
  | nil => exact h
  | cons row rows ih =>
    exact ih (max_le h (hs row List.mem_cons_self)) (fun r hr => hs r (List.mem_cons_of_mem _ hr))

private theorem row_length_le_code {row : List ℕ} {rows : List (List ℕ)} (hr : row ∈ rows) :
    row.length ≤ (rowCode rows).length := by
  induction rows with
  | nil => simp at hr
  | cons r rows ih =>
    rw [rowCode_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have := ih hr
      omega

private structure DecodedLayout {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (D : TreeData n) (m : ℕ → ℕ) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  nReg : m 16 = n
  graphStart : m 17 = 65
  allowedBase : m 18 = 64 + (instanceWords G L D).length
  radix : m 19 = rowMax 1 (inputRows L)
  bReg : m 20 = D.count
  treeGraphStart : m 21 = treeStart G L + 1
  bagsBase : m 22 = m 18 + n
  maxBagSize : m 23 = rowMax 0 (bagRows D)
  heap : m 24 = m 22 + D.count
  words : readSlice m 64 (instanceWords G L D)
  allowedPointers : readSlice m (m 18) (rowPointers (listStart G) (inputRows L))
  bagPointers : readSlice m (m 22) (rowPointers (bagStart G L D) (bagRows D))
  zeroHeap : ∀ i, m 24 ≤ i → m i = 0

set_option maxHeartbeats 1200000 in
open MinrankTW RAMLib in
private theorem exec_decoder {P : List Instr} {base B n k : ℕ} (G : GraphInput n)
    (L : Fin n → Finset (Fin k)) (D : TreeData n)
    (hc : Contains P base decoder) (hcode : base + decoder.len ≤ B)
    (hB : 66 + (instanceWords G L D).length + n + D.count ≤ B)
    (hword : ∀ i < (instanceWords G L D).length, (instanceWords G L D).getD i 0 ≤ B) :
    ∃ m t, Exec P base decoder.len B (initialMemory (instanceWords G L D)) m t ∧
      t ≤ 7 * (instanceWords G L D).length + 14*n + 14*D.count + 36 ∧ DecodedLayout G L D m := by
  let x := instanceWords G L D
  let C := inputRows L
  let X := bagRows D
  let a₀ := 64 + x.length
  let a₁ := a₀ + n
  let a₂ := a₁ + D.count
  have ha₀ : a₀ = 64 + x.length := rfl
  have ha₁ : a₁ = a₀ + n := rfl
  have ha₂ : a₂ = a₁ + D.count := rfl
  have hCap : a₂ + 2 ≤ B := by dsimp [a₂, a₁, a₀, x]; omega
  have hC : C.length = n := by simp [C, inputRows]
  have hX : X.length = D.count := by simp [X, bagRows]
  have len : a₀ = bagStart G L D + (rowCode X).length := instanceWords_length G L D
  have hs : treeStart G L + 1 + D.count*D.count = bagStart G L D := rfl
  have hnSq : n*n ≤ x.length := by
    dsimp [a₀, bagStart, treeStart, listStart] at len
    omega
  have hn : n ≤ x.length := (Nat.le_mul_self n).trans hnSq
  have hb : D.count ≤ B := by omega
  have hsrc : 16 ≤ listStart G := by dsimp [listStart]; omega
  have hbaseT : treeStart G L ≤ a₀ := by omega
  have hbaseX : 16 ≤ bagStart G L D := by dsimp [bagStart, treeStart, listStart]; omega
  simp only [decoder, Stmt.len] at hcode
  have hcG := hc.seq_right.seq_left
  have hcLists := hc.seq_right.seq_right.seq_left
  have hcT := hc.seq_right.seq_right.seq_right.seq_left
  have hcBags := hc.seq_right.seq_right.seq_right.seq_right.seq_left
  have hcFinish := hc.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨m₀, t₀, ht₀, he₀, hrel, hdone⟩ :=
    exec_relocateInput (B := B) hc.seq_left (by omega) (by change a₀ ≤ B; omega) hword
  have hlen₀ : m₀ 0 = x.length := hrel.1
  have h0 : m₀ 2 = 0 := hrel.2.1
  have h1 : m₀ 3 = 1 := hrel.2.2.1
  have hHead : m₀ 64 = n := by
    have h := hrel.2.2.2.2.2.2.2.1 0 (by omega) (by simp [instanceWords, graphCode])
    simpa [x, instanceWords, graphCode] using h
  obtain ⟨m₁, t₁, he₁, ht₁, ready₁⟩ := exec_graphDecoder (B := B) hcG (by omega)
    h0 h1 hlen₀ hHead hn (by omega) (by omega)
  have r₁ : m₁ 10 = listStart G := ready₁.src
  have r₂ : m₁ 12 = a₀ := ready₁.dst
  have hsliceC : readSlice m₀ (listStart G) (rowCode C) := by
    have h := relocated_slice (pre := graphCode G ++ [k]) (words := rowCode C)
      (post := graphCode D.tree ++ rowCode X)
      (by simp [instanceWords_chunks, C, X, List.append_assoc]) hrel hdone
    convert h using 2 <;> simp [listStart, graphCode_length] <;> omega
  have hcRead : readSlice m₁ (m₁ 10) (rowCode C) := by
    rw [r₁]
    intro i hi
    rw [ready₁.frame _ (by dsimp [listStart]; omega), hsliceC i hi]
  obtain ⟨m₂, he₂, postC⟩ := exec_pointerLoop (B := B) hcLists
    (by omega) (by omega) C m₁ ready₁.zero ready₁.one (ready₁.count.trans hC.symm)
    (r₁.symm ▸ hsrc) (by rw [r₁, r₂]; change treeStart G L ≤ a₀; exact hbaseT)
    (by rw [r₂, hC]; change a₁ ≤ B; omega)
    (by rw [ready₁.maxLen]; omega) hcRead
  have posts₂ : m₂ 10 = treeStart G L := by rw [postC.src, r₁]; rfl
  have postd₂ : m₂ 12 = a₁ := by rw [postC.dst, r₂, hC]
  have frame₂ (i : ℕ) (hi : (i < 10 ∨ 16 ≤ i)) (ha : i < a₀ ∨ a₁ ≤ i) : m₂ i = m₁ i := by
    apply postC.frame i hi
    rw [r₂, hC]
    exact ha
  have hsliceT : readSlice m₀ (treeStart G L) (graphCode D.tree) := by
    have h := relocated_slice (pre := graphCode G ++ [k] ++ rowCode C) (words := graphCode D.tree)
      (post := rowCode X) (instanceWords_chunks G L D) hrel hdone
    convert h using 2 <;> simp [treeStart, listStart, graphCode_length, C] <;> omega
  have hTreeWord : m₂ (treeStart G L) = D.count := by
    have hi : treeStart G L < a₀ := by omega
    have hz' : (0 : ℕ) < (graphCode D.tree).length := by simp [graphCode_length]
    have hp := hsliceT 0 hz'
    rw [frame₂ _ (by dsimp [treeStart, listStart]; omega) (Or.inl hi),
      ready₁.frame _ (by dsimp [treeStart, listStart]; omega)]
    simpa [graphCode] using hp
  have hmaxC : m₂ 13 ≤ B := by
    rw [postC.maxLen, ready₁.maxLen]
    exact rowMax_le (by omega) (fun r hr => (row_length_le_code hr).trans (by
      change listStart G + (rowCode C).length ≤ a₀ at hbaseT; omega))
  obtain ⟨m₃, t₃, he₃, ht₃, ready₃⟩ := exec_treeDecoder (B := B) hcT (by omega)
    (by rw [frame₂ 2 (by omega) (Or.inl (by dsimp [a₀]; omega)), ready₁.zero])
    (by rw [frame₂ 3 (by omega) (Or.inl (by dsimp [a₀]; omega)), ready₁.one])
    posts₂ postd₂ hmaxC hTreeWord hb (by omega) (by dsimp [treeStart, listStart]; omega) (by omega) (by omega)
  have postSrc₃ : m₃ 10 = bagStart G L D := ready₃.src
  have hsliceX : readSlice m₀ (bagStart G L D) (rowCode X) := by
    have h := relocated_slice (pre := graphCode G ++ [k] ++ rowCode C ++ graphCode D.tree)
      (words := rowCode X) (post := [])
      (by simpa [x] using instanceWords_chunks G L D) hrel hdone
    convert h using 2 <;> simp [bagStart, treeStart, listStart, graphCode_length, C] <;> omega
  have readX : readSlice m₃ (m₃ 10) (rowCode X) := by
    rw [postSrc₃]
    intro i hi
    have h64 : 64 ≤ bagStart G L D + i := by dsimp [bagStart, treeStart, listStart]; omega
    rw [ready₃.frame _ (Or.inr h64), frame₂ _ (by omega) (Or.inl (by omega)),
      ready₁.frame _ h64, hsliceX i hi]
  obtain ⟨m₄, he₄, postX⟩ := exec_pointerLoop (B := B) hcBags (by omega) (by omega) X m₃ ready₃.zero ready₃.one
    (ready₃.count.trans hX.symm) (postSrc₃.symm ▸ hbaseX)
    (by rw [postSrc₃, ready₃.dst, ← len]; dsimp [a₁]; omega)
    (by rw [ready₃.dst, hX]; exact le_trans (le_refl a₂) (by omega))
    (by rw [ready₃.maxLen]; omega) readX
  have frame₄ (i : ℕ) (hi : i < 10 ∨ 16 ≤ i) (ha : i < a₁ ∨ a₂ ≤ i) : m₄ i = m₃ i := by
    apply postX.frame i hi
    rw [ready₃.dst, hX]
    exact ha
  have hZ : m₄ 2 = 0 := by rw [frame₄ 2 (by omega) (Or.inl (by dsimp [a₁, a₀]; omega)), ready₃.zero]
  have hD₄ : m₄ 12 = a₂ := by rw [postX.dst, ready₃.dst, hX]
  have hM₄ : m₄ 13 ≤ B := by
    rw [postX.maxLen, ready₃.maxLen]
    exact rowMax_le (by omega) (fun r hr => (row_length_le_code hr).trans (by omega))
  have hsafe : linearSafe B m₄ decodeFinish := by
    simp [linearSafe, decodeFinish, Basic.safe, Basic.effect, hZ, hM₄, hD₄] <;> omega
  let out := decodeFinish.foldl Basic.effect m₄
  have heF := exec_linear decodeFinish hcFinish hsafe
  have cap := he₀.seq (he₁.seq (he₂.seq (he₃.seq (he₄.seq heF))))
  have frameF (i : ℕ) (h23 : i ≠ 23) (h24 : i ≠ 24) : out i = m₄ i := by
    simp [out, decodeFinish, Basic.effect, h23, h24]
  have small₄ (i : ℕ) (hi : i < 10 ∨ 16 ≤ i) (hlt : i < 64) : m₄ i = m₃ i :=
    frame₄ _ hi (Or.inl (by dsimp [a₁, a₀]; omega))
  have small₂ (i : ℕ) (hi : i < 10 ∨ 16 ≤ i) (hlt : i < 64) : m₂ i = m₁ i :=
    frame₂ _ hi (Or.inl (by dsimp [a₀]; omega))
  have heapEq : out 24 = a₂ := by simp [out, decodeFinish, Basic.effect, hZ, hD₄]
  have allowEq : out 18 = a₀ := by
    rw [frameF 18 (by decide) (by decide), small₄ 18 (by decide) (by decide),
      ready₃.frame 18 (Or.inl (by decide)), small₂ 18 (by decide) (by decide), ready₁.allowedTable]
  have bagEq : out 22 = a₁ := by
    rw [frameF 22 (by decide) (by decide), small₄ 22 (by decide) (by decide), ready₃.bagsTable]
  refine ⟨out, _, cap, ?_, ?_⟩
  · norm_num [decodeFinish, hC, hX]
    omega
  · constructor
    · rw [frameF 2 (by decide) (by decide), hZ]
    · rw [frameF 3 (by decide) (by decide), small₄ 3 (by decide) (by decide), ready₃.one]
    · rw [frameF 16 (by decide) (by decide), small₄ 16 (by decide) (by decide),
        ready₃.frame 16 (Or.inl (by decide)), small₂ 16 (by decide) (by decide), ready₁.nReg]
    · rw [frameF 17 (by decide) (by decide), small₄ 17 (by decide) (by decide),
        ready₃.frame 17 (Or.inl (by decide)), small₂ 17 (by decide) (by decide), ready₁.graphStart]
    · exact allowEq
    · rw [frameF 19 (by decide) (by decide), small₄ 19 (by decide) (by decide),
        ready₃.radix, postC.maxLen, ready₁.maxLen]
      rfl
    · rw [frameF 20 (by decide) (by decide), small₄ 20 (by decide) (by decide), ready₃.bReg]
    · rw [frameF 21 (by decide) (by decide), small₄ 21 (by decide) (by decide), ready₃.treeGraphStart]
    · rw [bagEq, allowEq]
    · simp [out, decodeFinish, Basic.effect, hZ, postX.maxLen, ready₃.maxLen, rowMax, X]
    · rw [heapEq, bagEq]
    · intro i hi
      change i < x.length at hi
      have hAddr : 64 ≤ 64+i := by omega
      have ha : 64+i < a₀ := by rw [ha₀]; omega
      have ha' : 64+i < a₁ := by omega
      rw [frameF _ (by omega) (by omega), frame₄ _ (by omega) (Or.inl ha'),
        ready₃.frame _ (Or.inr hAddr), frame₂ _ (by omega) (Or.inl ha), ready₁.frame _ hAddr]
      exact hrel.2.2.2.2.2.2.2.1 _ (by omega) hi
    · rw [allowEq]
      intro i hi
      have hi' : i < n := by simpa [rowPointers_length, inputRows] using hi
      have hAddr : 64 ≤ a₀+i := by dsimp [a₀]; omega
      rw [frameF _ (by omega) (by omega), frame₄ _ (by omega) (Or.inl (by dsimp [a₁]; omega)), ready₃.frame _ (Or.inr hAddr)]
      simpa [r₂, r₁] using postC.table i (by simpa [r₁] using hi)
    · rw [bagEq]
      intro i hi
      have hAddr : 64 ≤ a₁+i := by dsimp [a₁, a₀]; omega
      rw [frameF _ (by omega) (by omega)]
      simpa [ready₃.dst, postSrc₃] using postX.table i (by simpa [postSrc₃] using hi)
    · intro i hi
      rw [heapEq] at hi
      have h64 : 64 ≤ i := by dsimp [a₂, a₁, a₀] at hi; omega
      rw [frameF _ (by omega) (by omega), frame₄ _ (by omega) (Or.inr hi), ready₃.frame _ (Or.inr h64),
        frame₂ _ (by omega) (Or.inr (by dsimp [a₂] at hi; omega)), ready₁.frame _ h64]
      have hge : 64 + x.length ≤ i := by omega
      exact hrel.2.2.2.2.2.2.2.2 i hge

private def packSetup : List Basic :=
  [.sub 31 31 3, .add 34 32 31, .load 35 34, .add 4 33 2, .add 5 19 2]

private def packFinish : List Basic := [.add 33 35 6]

open RAMLib in
private def packBody : Stmt :=
  .seq (linearCode packSetup) (.seq mulSmall (linearCode packFinish))

open RAMLib in
private def packLoop : Stmt := .whileNz 2 31 packBody

private structure PackStepPost (before after : ℕ → ℕ) : Prop where
  count : after 31 = before 31 - 1
  accum : after 33 = before (before 32 + (before 31 - 1)) + before 19 * before 33
  frame : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 31 → i ≠ 33 → i ≠ 34 → i ≠ 35 → after i = before i

open MinrankTW RAMLib in
private theorem exec_packBody {P : List Instr} {base B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base packBody) (hcode : base + packBody.len ≤ B) (hB : 35 ≤ B)
    (hz : m 2 = 0) (ho : m 3 = 1) (hr : m 19 ≤ B) (hcnt : m 31 ≤ B)
    (hMinAddr : 64 ≤ m 32) (hAddr : m 32 + m 31 ≤ B) (hAcc : m 33 ≤ B) (hMul : m 33 * m 19 ≤ B)
    (hVal : m (m 32 + (m 31 - 1)) ≤ B) :
    ∃ out t, t ≤ 4 * m 19 + 9 ∧ Exec P base packBody.len B m out t ∧ PackStepPost m out := by
  let a := packSetup.foldl Basic.effect m
  have h31 : m 32 + (m 31 - 1) ≠ 31 := by omega
  have h34 : m 32 + (m 31 - 1) ≠ 34 := by omega
  have hs : linearSafe B m packSetup := by
    simp [linearSafe, packSetup, Basic.safe, Basic.effect, hz, ho, hVal, hAcc, hr, h31, h34] <;> omega
  have ha := exec_linear packSetup hc.seq_left hs
  have a2 : a 2 = 0 := by simp [a, packSetup, Basic.effect, hz]
  have a3 : a 3 = 1 := by simp [a, packSetup, Basic.effect, ho]
  have a4 : a 4 = m 33 := by simp [a, packSetup, Basic.effect, hz]
  have a5 : a 5 = m 19 := by simp [a, packSetup, Basic.effect, hz]
  obtain ⟨tm, htm, hm⟩ := exec_mulSmall (B := B) (m := a) hc.seq_right.seq_left a2 a3
    (by change base + ((linearCode packSetup).len + (mulSmall.len + (linearCode packFinish).len)) ≤ B at hcode
        omega) (by omega) (by rw [a4]; exact hAcc) (by rw [a5]; exact hr) (by rw [a4, a5]; exact hMul)
  let b := mulMem a 0
  have b6 : b 6 = m 33 * m 19 := by simp [b, mulMem, a4, a5]
  have b35 : b 35 = m (m 32 + (m 31 - 1)) := by
    simp [b, mulMem, a, packSetup, Basic.effect, ho, h31, h34]
  have hs' : linearSafe B b packFinish := by
    simp [linearSafe, packFinish, Basic.safe, hB, b6, b35, hVal, hMul] <;> omega
  have hF := exec_linear packFinish hc.seq_right.seq_right hs'
  refine ⟨packFinish.foldl Basic.effect b, _, ?_, ha.seq (hm.seq hF), ?_⟩
  · norm_num [packSetup, packFinish]
    omega
  · constructor
    · simp [packFinish, Basic.effect, b, mulMem, a, packSetup, ho]
    · simp [packFinish, Basic.effect, b6, b35, Nat.mul_comm]
    · intro i h4 h5 h6 h7 h31 h33 h34 h35
      simp [packFinish, Basic.effect, b, mulMem, a, packSetup, h4, h5, h6, h7, h31, h33, h34, h35]

private structure PackPost (digits : List ℕ) (before after : ℕ → ℕ) : Prop where
  count : after 31 = 0
  accum : after 33 = Nat.ofDigits (before 19) digits + before 19 ^ digits.length * before 33
  frame : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 31 → i ≠ 33 → i ≠ 34 → i ≠ 35 → after i = before i

open MinrankTW RAMLib in
private theorem exec_packLoop {P : List Instr} {base B : ℕ} (hc : Contains P base packLoop)
    (hcode : base + packLoop.len ≤ B) (hB : 35 ≤ B) (digits : List ℕ) (m : ℕ → ℕ)
    (hz : m 2 = 0) (ho : m 3 = 1) (hr : 1 ≤ m 19) (hrB : m 19 ≤ B)
    (hcnt : m 31 = digits.length) (hLo : 64 ≤ m 32) (hAddr : m 32 + m 31 ≤ B)
    (hVal : ∀ v ∈ digits, v < m 19) (hRead : readSlice m (m 32) digits)
    (hAcc : m 19 ^ digits.length * (m 33 + 1) ≤ B) :
    ∃ out t, t ≤ digits.length * (4*m 19 + 11) + 1 ∧ Exec P base packLoop.len B m out t ∧
      PackPost digits m out := by
  have hpc : base + 2 + packBody.len ≤ B := hcode
  induction digits using List.reverseRecOn generalizing m with
  | nil =>
    exact ⟨m, 1, by simp, Exec.whileNz_exit hc (by omega) hpc (by simpa using hcnt),
      by constructor <;> simp_all⟩
  | append_singleton digits d ih =>
    have hlen : (digits ++ [d]).length = digits.length + 1 := by simp
    have hd : d < m 19 := hVal _ (by simp)
    have hGet : m (m 32 + (m 31 - 1)) = d := by
      rw [hcnt, hlen, Nat.add_sub_cancel]
      have hh := hRead digits.length (by omega)
      rw [hh, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    have hm : m 33 * m 19 ≤ B := calc
      _ ≤ m 19 * (m 33 + 1) := by
        rw [Nat.mul_comm (m 33)]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ m 19 ^ (digits ++ [d]).length * (m 33 + 1) := by
        apply Nat.mul_le_mul_right
        simpa only [pow_one] using (pow_le_pow_right₀ hr (show 1 ≤ (digits ++ [d]).length by omega))
      _ ≤ _ := hAcc
    have hAccB : m 33 ≤ B := (Nat.le_mul_of_pos_right _ (by omega)).trans hm
    obtain ⟨mid, tm, htm, he, post⟩ := exec_packBody (B := B) hc.whileNz_body
      (by omega) hB hz ho hrB (by omega) hLo hAddr hAccB hm (by rw [hGet]; omega)
    have frameMid (i : ℕ) (hi : i < 4 ∨ (8 ≤ i ∧ i < 31) ∨ 64 ≤ i) : mid i = m i :=
      post.frame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcount : mid 31 = digits.length := by rw [post.count, hcnt, hlen, Nat.add_sub_cancel]
    have hmidacc : mid 33 = d + m 19 * m 33 := by rw [post.accum, hGet]
    have hrad := frameMid 19 (by omega)
    have hstart := post.frame 32 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have hB' : mid 19 ^ digits.length * (mid 33 + 1) ≤ B := by
      rw [hrad, hmidacc]
      calc
        _ ≤ m 19 ^ digits.length * (m 19 * (m 33 + 1)) := by
          apply Nat.mul_le_mul_left
          rw [Nat.mul_add, Nat.mul_one]
          omega
        _ = m 19 ^ (digits ++ [d]).length * (m 33 + 1) := by rw [hlen, pow_succ, Nat.mul_assoc]
        _ ≤ _ := hAcc
    have hRead' : readSlice mid (mid 32) digits := by
      rw [hstart]
      intro i hi
      rw [frameMid _ (by omega), hRead _ (by omega)]
      exact List.getD_append _ _ _ _ hi
    have h2 : mid 2 = 0 := by rw [frameMid 2 (by omega), hz]
    obtain ⟨out, t, ht, he', post'⟩ := ih mid h2 (by rw [frameMid 3 (by omega), ho])
      (by rw [hrad]; exact hr) (by rw [hrad]; exact hrB) hcount (by rw [hstart]; exact hLo)
      (by rw [hstart, hcount]; omega) (fun v hv => by rw [hrad]; exact hVal v (List.mem_append_left _ hv)) hRead' hB'
    refine ⟨out, 1+tm+1+t, ?_, ?_, ?_⟩
    · rw [hlen, Nat.add_mul, one_mul]
      rw [hrad] at ht
      omega
    · exact Exec.whileNz_step hc (by omega) (by omega) hpc (by omega) (by omega) h2 he he'
    · constructor
      · exact post'.count
      · rw [post'.accum, hrad, hmidacc, Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, pow_succ]
        ring
      · intro i h4 h5 h6 h7 h31 h33 h34 h35
        rw [post'.frame i h4 h5 h6 h7 h31 h33 h34 h35, post.frame i h4 h5 h6 h7 h31 h33 h34 h35]

private def nextDigits (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => if d + 1 < a then (d+1) :: ds else 0 :: nextDigits a ds

private theorem nextDigits_valid {a : ℕ} (ha : 0 < a) (ds : List ℕ)
    (h : ∀ d ∈ ds, d < a) : (nextDigits a ds).length = ds.length ∧ ∀ d ∈ nextDigits a ds, d < a := by
  induction ds with
  | nil => simp [nextDigits]
  | cons d ds ih =>
    have ht : ∀ d ∈ ds, d < a := fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨ihL, ihV⟩ := ih ht
    by_cases hc : d+1 < a
    · simpa [nextDigits, hc] using ht
    · simpa [nextDigits, hc, ihL, ha] using ihV

private theorem digits_code_lt {a : ℕ} (ha : 0 < a) (ds : List ℕ) (h : ∀ d ∈ ds, d < a) :
    Nat.ofDigits a ds < a^ds.length := by
  by_cases h1 : 1 < a
  · exact Nat.ofDigits_lt_base_pow_length h1 h
  · have ha1 : a = 1 := by omega
    subst a
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd : d = 0 := by have := h d List.mem_cons_self; omega
      rw [Nat.ofDigits_cons, hd]
      simpa using ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem nextDigits_code {a : ℕ} (ha : 0 < a) (ds : List ℕ)
    (h : ∀ d ∈ ds, d < a) :
    Nat.ofDigits a (nextDigits a ds) = (Nat.ofDigits a ds + 1) % (a^ds.length) := by
  induction ds with
  | nil => simp [nextDigits]
  | cons d ds ih =>
    have ht : ∀ d ∈ ds, d < a := fun v hv => h v (List.mem_cons_of_mem _ hv)
    by_cases hn : d + 1 < a
    · have hm := digits_code_lt ha (nextDigits a (d :: ds)) (nextDigits_valid ha (d :: ds) h).2
      rw [(nextDigits_valid ha (d :: ds) h).1] at hm
      simp only [nextDigits, if_pos hn, Nat.ofDigits_cons] at hm ⊢
      rw [Nat.mod_eq_of_lt (show d + a * Nat.ofDigits a ds + 1 < a^(d :: ds).length by omega)]
      omega
    · have hd : d + 1 = a := by have := h d List.mem_cons_self; omega
      simp only [nextDigits, if_neg hn, Nat.ofDigits_cons, zero_add, ih ht, List.length_cons, pow_succ']
      have hadd : d + a * Nat.ofDigits a ds + 1 = a * (Nat.ofDigits a ds + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hadd, Nat.mul_mod_mul_left]

private def enumeratedDigits (a len i : ℕ) : List ℕ :=
  (nextDigits a)^[i] (List.replicate len 0)

private theorem enumeratedDigits_spec {a : ℕ} (ha : 0 < a) (len i : ℕ) :
    (enumeratedDigits a len i).length = len ∧
      (∀ d ∈ enumeratedDigits a len i, d < a) ∧
      Nat.ofDigits a (enumeratedDigits a len i) = i % (a^len) := by
  induction i with
  | zero =>
    simp [enumeratedDigits, ha, Nat.ofDigits_replicate_zero]
  | succ i ih =>
    have he : enumeratedDigits a len (i+1) = nextDigits a (enumeratedDigits a len i) :=
      Function.iterate_succ_apply' ..
    rw [he]
    have ⟨hl, hv⟩ := nextDigits_valid ha _ ih.2.1
    refine ⟨hl.trans ih.1, hv, ?_⟩
    rw [nextDigits_code ha _ ih.2.1, ih.1, ih.2.2, Nat.mod_add_mod]

private def bumpSetup : List Basic := [.load 34 32, .add 34 34 3, .sub 35 19 34]
private def bumpCarry : List Basic := [.store 32 2, .add 32 32 3, .sub 31 31 3]
private def bumpFinish : List Basic := [.store 32 34, .const 31 0]

open RAMLib in
private def bumpBody : Stmt :=
  .seq (linearCode bumpSetup) (.ifZero 2 35 (linearCode bumpCarry) (linearCode bumpFinish))

open RAMLib in
private def bumpLoop : Stmt := .whileNz 2 31 bumpBody

private structure BumpStepPost (before after : ℕ → ℕ) (d : ℕ) : Prop where
  cell : after (before 32) = if d+1 < before 19 then d+1 else 0
  count : after 31 = if d+1 < before 19 then 0 else before 31 - 1
  ptr : after 32 = if d+1 < before 19 then before 32 else before 32 + 1
  frame : ∀ i, i ≠ before 32 → i ≠ 31 → i ≠ 32 → i ≠ 34 → i ≠ 35 → after i = before i

open MinrankTW RAMLib in
private theorem exec_bumpBody {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} {d : ℕ}
    (hc : Contains P base bumpBody) (hcode : base + bumpBody.len ≤ B) (hB : 35 ≤ B)
    (hz : m 2 = 0) (ho : m 3 = 1) (hrB : m 19 ≤ B) (hcnt : m 31 ≤ B)
    (hLo : 64 ≤ m 32) (hAddr : m 32 ≤ B) (hd : d < m 19) (he : m (m 32) = d) :
    ∃ out t, t ≤ 8 ∧ Exec P base bumpBody.len B m out t ∧ BumpStepPost m out d := by
  let mid := bumpSetup.foldl Basic.effect m
  have safe : linearSafe B m bumpSetup := by
    simp [bumpSetup, linearSafe, Basic.safe, Basic.effect, he, ho, hAddr, hrB] <;> omega
  have hex := exec_linear bumpSetup hc.seq_left safe
  have hcond : mid 35 = m 19 - (d+1) := by simp [mid, bumpSetup, Basic.effect, ho, he]
  have hmid (i : ℕ) (h34 : i ≠ 34) (h35 : i ≠ 35) : mid i = m i := by
    simp [mid, bumpSetup, Basic.effect, h34, h35]
  have hmid34 : mid 34 = d+1 := by simp [mid, bumpSetup, Basic.effect, ho, he]
  have hmid32 : mid 32 = m 32 := hmid 32 (by decide) (by decide)
  have hmid31 : mid 31 = m 31 := hmid 31 (by decide) (by decide)
  have hmid2 : mid 2 = 0 := (hmid 2 (by decide) (by decide)).trans hz
  have hmid3 : mid 3 = 1 := (hmid 3 (by decide) (by decide)).trans ho
  have hptr (i : ℕ) (hi : i < 64) : i ≠ m 32 := by omega
  have hcIf := hc.seq_right
  have hj : base + (linearCode bumpSetup).len + 2 + (linearCode bumpFinish).len +
      (linearCode bumpCarry).len ≤ B := by
    change base + ((linearCode bumpSetup).len + (2 + (linearCode bumpFinish).len +
      (linearCode bumpCarry).len)) ≤ B at hcode
    omega
  by_cases hlt : d+1 < m 19
  · let out := bumpFinish.foldl Basic.effect mid
    have hs : linearSafe B mid bumpFinish := by
      simp [linearSafe, bumpFinish, Basic.safe, hmid32, hmid34] <;> omega
    have hb := exec_linear bumpFinish hcIf.ifZero_else hs
    have hOut2 : out 2 = 0 := by
      simp [out, bumpFinish, Basic.effect, hmid32, hptr 2 (by decide), hmid2]
    have br := Exec.ifZero_false hcIf (by omega) (by omega) hj (by rw [hcond]; omega)
      (by rw [hcond]; omega) hOut2 hb
    refine ⟨out, _, by decide, hex.seq br, ?_⟩
    constructor
    · simp [out, bumpFinish, Basic.effect, hmid32, hmid34, show m 32 ≠ 31 by omega, hlt]
    · simp [out, bumpFinish, Basic.effect, hlt]
    · simp [out, bumpFinish, Basic.effect, hmid32, hlt, hptr 32 (by decide)]
    · intro i hd' h31 h32 h34 h35
      simp [out, bumpFinish, Basic.effect, hmid32, hd', h31, hmid i h34 h35]
  · let out := bumpCarry.foldl Basic.effect mid
    have hs : linearSafe B mid bumpCarry := by
      simp [linearSafe, bumpCarry, Basic.safe, Basic.effect, hmid32, hmid31, hmid2, hmid3,
        hptr 31 (by decide), hptr 32 (by decide), hptr 3 (by decide)] <;> omega
    have hb := exec_linear bumpCarry hcIf.ifZero_then hs
    have br := Exec.ifZero_true hcIf (by omega) (by omega) (by rw [hcond]; omega) hb
    refine ⟨out, _, by decide, hex.seq br, ?_⟩
    constructor
    · simp [out, bumpCarry, Basic.effect, hmid32, hmid2, show m 32 ≠ 31 by omega, show m 32 ≠ 32 by omega, hlt]
    · simp [out, bumpCarry, Basic.effect, hmid32, hmid31, hmid3, hptr 31 (by decide), hptr 3 (by decide), hlt]
    · simp [out, bumpCarry, Basic.effect, hmid32, hmid3, hptr 32 (by decide), hptr 3 (by decide), hlt]
    · intro i hd' h31 h32 h34 h35
      simp [out, bumpCarry, Basic.effect, hmid32, hd', h31, h32, hmid i h34 h35]

private structure BumpPost (before after : ℕ → ℕ) (digits : List ℕ) : Prop where
  count : after 31 = 0
  values : readSlice after (before 32) (nextDigits (before 19) digits)
  frame : ∀ i, (i < before 32 ∨ before 32 + digits.length ≤ i) →
    i ≠ 31 → i ≠ 32 → i ≠ 34 → i ≠ 35 → after i = before i

open MinrankTW RAMLib in
private theorem exec_bumpLoop {P : List Instr} {base B : ℕ} (hc : Contains P base bumpLoop)
    (hcode : base + bumpLoop.len ≤ B) (hB : 35 ≤ B) (digits : List ℕ) (m : ℕ → ℕ)
    (hz : m 2 = 0) (ho : m 3 = 1) (hrB : m 19 ≤ B) (hcnt : m 31 = digits.length)
    (hLo : 64 ≤ m 32) (hAddr : m 32 + m 31 ≤ B)
    (hVal : ∀ v ∈ digits, v < m 19) (hRead : readSlice m (m 32) digits) :
    ∃ out t, t ≤ 10*digits.length+1 ∧ Exec P base bumpLoop.len B m out t ∧ BumpPost m out digits := by
  have hpc : base + 2 + bumpBody.len ≤ B := hcode
  induction digits generalizing m with
  | nil =>
    refine ⟨m, 1, by simp, Exec.whileNz_exit hc (by omega) hpc (by simpa using hcnt), ?_⟩
    exact ⟨by simpa using hcnt, by simp [nextDigits, readSlice], fun _ _ _ _ _ _ => rfl⟩
  | cons d ds ih =>
    have hd := hVal d List.mem_cons_self
    have hlen : m 31 = ds.length+1 := hcnt
    have hGet : m (m 32) = d := by simpa using hRead 0 (by simp)
    obtain ⟨mid, tm, htm, he, post⟩ := exec_bumpBody (B := B) hc.whileNz_body (by omega)
      hB hz ho hrB (by omega) hLo (by omega) hd hGet
    have frameMid (i : ℕ) (hi : i < 31) : mid i = m i :=
      post.frame i (by omega) (by omega) (by omega) (by omega) (by omega)
    have midz := (frameMid 2 (by omega)).trans hz
    have mido := (frameMid 3 (by omega)).trans ho
    have midr := frameMid 19 (by omega)
    have stepRun {out : ℕ → ℕ} {t : ℕ} (hr : Exec P base bumpLoop.len B mid out t) :
        Exec P base bumpLoop.len B m out (1+tm+1+t) :=
      Exec.whileNz_step hc (by omega) (by omega) hpc (by omega) (by omega) midz he hr
    by_cases hlt : d+1 < m 19
    · have hzero : mid 31 = 0 := by rw [post.count, if_pos hlt]
      have he' := Exec.whileNz_exit hc (by omega) hpc hzero
      refine ⟨mid, 1+tm+1+1, by simp; omega, stepRun he', hzero, ?_, ?_⟩
      · simp only [nextDigits, if_pos hlt]
        intro i hi
        cases i with
        | zero => simpa [hlt] using post.cell
        | succ i =>
          have hir : i+1 < (d :: ds).length := by simpa using hi
          rw [post.frame _ (by omega) (by omega) (by omega) (by omega) (by omega), hRead _ hir]
          rfl
      · intro i hi h31 h32 h34 h35
        exact post.frame i (by simp at hi; omega) h31 h32 h34 h35
    · have hmidCnt : mid 31 = ds.length := by rw [post.count, if_neg hlt, hlen, Nat.add_sub_cancel]
      have hmidPtr : mid 32 = m 32 + 1 := by rw [post.ptr, if_neg hlt]
      have htail : readSlice mid (mid 32) ds := by
        intro i hi
        rw [hmidPtr, post.frame _ (by omega) (by omega) (by omega) (by omega) (by omega),
          Nat.add_assoc, Nat.add_comm 1 i, hRead _ (by simpa)]
        rfl
      obtain ⟨out, t, ht, he', post'⟩ := ih mid midz mido (by rw [midr]; exact hrB) hmidCnt
        (by rw [hmidPtr]; omega) (by rw [hmidPtr, hmidCnt]; omega)
        (fun v hv => by rw [midr]; exact hVal v (List.mem_cons_of_mem _ hv)) htail
      refine ⟨out, 1+tm+1+t, by simp; omega, stepRun he', post'.count, ?_, ?_⟩
      · simp only [nextDigits, if_neg hlt]
        intro i hi
        cases i with
        | zero =>
          simpa [hlt] using (post'.frame (m 32) (Or.inl (by rw [hmidPtr]; omega))
            (by omega) (by omega) (by omega) (by omega)).trans (by simpa [hlt] using post.cell)
        | succ i =>
          have hir : i < (nextDigits (mid 19) ds).length := by simpa [midr] using hi
          simpa [hmidPtr, midr, Nat.add_assoc, Nat.add_comm 1 i] using post'.values i hir
      · intro i hi h31 h32 h34 h35
        have hi' : i < mid 32 ∨ mid 32 + ds.length ≤ i := by
          rw [hmidPtr]
          simp at hi
          omega
        rw [post'.frame i hi' h31 h32 h34 h35, post.frame i (by simp at hi; omega) h31 h32 h34 h35]

private def fillBody : List Basic := [.store 32 33, .add 32 32 3, .sub 31 31 3]

open RAMLib in
private def fillLoop : Stmt := .whileNz 2 31 (linearCode fillBody)

private structure FillPost (before after : ℕ → ℕ) (count : ℕ) : Prop where
  countZero : after 31 = 0
  endPtr : after 32 = before 32 + count
  filled : ∀ i < count, after (before 32+i) = before 33
  frame : ∀ i, (i < before 32 ∨ before 32 + count ≤ i) → i ≠ 31 → i ≠ 32 → after i = before i

open MinrankTW RAMLib in
private theorem exec_fillLoop {P : List Instr} {base B : ℕ} (hc : Contains P base fillLoop)
    (hcode : base + fillLoop.len ≤ B) (hB : 33 ≤ B) (m : ℕ → ℕ) (count : ℕ)
    (hz : m 2 = 0) (ho : m 3 = 1) (hcnt : m 31 = count) (hLo : 64 ≤ m 32)
    (hAddr : m 32 + count ≤ B) (hVal : m 33 ≤ B) :
    ∃ out, Exec P base fillLoop.len B m out (5*count+1) ∧ FillPost m out count := by
  have hpc : base + 2 + (linearCode fillBody).len ≤ B := hcode
  induction count generalizing m with
  | zero =>
    refine ⟨m, Exec.whileNz_exit hc (by omega) hpc hcnt, hcnt, by simp, fun _ hi => ?_, fun _ _ _ _ => rfl⟩
    omega
  | succ count ih =>
    have hmain : m 32 ≠ 31 := by omega
    have h32 : m 32 ≠ 32 := by omega
    have h3 : (3 : ℕ) ≠ m 32 := by omega
    have hs : linearSafe B m fillBody := by
      simp [linearSafe, Basic.safe, Basic.effect, fillBody, Ne.symm h32, Ne.symm hmain, h3, ho] <;> omega
    let mid := fillBody.foldl Basic.effect m
    have he := exec_linear fillBody hc.whileNz_body hs
    have hcnt' : mid 31 = count := by simp [mid, fillBody, Basic.effect, ho, hcnt, h3, Ne.symm hmain]
    have hp' : mid 32 = m 32 + 1 := by simp [mid, fillBody, Basic.effect, ho, h3, Ne.symm h32]
    have ha' : mid (m 32) = m 33 := by simp [mid, fillBody, Basic.effect, hmain, h32]
    have frame' (i : ℕ) (hi : i ≠ m 32) (h31 : i ≠ 31) (h32 : i ≠ 32) : mid i = m i := by
      simp [mid, fillBody, Basic.effect, hi, h31, h32]
    have hfZ : mid 2 = 0 := (frame' 2 (by omega) (by decide) (by decide)).trans hz
    have hfO : mid 3 = 1 := (frame' 3 (by omega) (by decide) (by decide)).trans ho
    have hfV : mid 33 = m 33 := frame' 33 (by omega) (by decide) (by decide)
    obtain ⟨out, he', post⟩ := ih mid hfZ hfO hcnt' (by rw [hp']; omega)
      (by rw [hp']; omega) (hfV.trans_le hVal)
    refine ⟨out, ?_, post.countZero, ?_, ?_, ?_⟩
    · have he'' := Exec.whileNz_step hc (by omega) (by omega) hpc (by omega) (by omega) hfZ he he'
      simpa [fillLoop, fillBody, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he''
    · rw [post.endPtr, hp']
      omega
    · intro i hi
      cases i with
      | zero =>
        simpa using (post.frame (m 32) (Or.inl (by rw [hp']; omega)) (by omega) (by omega)).trans ha'
      | succ i =>
        simpa [hp', hfV, Nat.add_assoc, Nat.add_comm 1 i] using post.filled i (by omega)
    · intro i hi h31 h32
      have hout : i < mid 32 ∨ mid 32 + count ≤ i := by rw [hp']; omega
      rw [post.frame _ hout h31 h32, frame' _ (by omega) h31 h32]

private theorem rowMax_initial_le (initial : ℕ) (rows : List (List ℕ)) : initial ≤ rowMax initial rows := by
  induction rows generalizing initial with
  | nil => exact le_rfl
  | cons row rows ih => exact (le_max_left ..).trans (ih _)

private theorem rowMax_ge {rows : List (List ℕ)} {initial : ℕ} {r : List ℕ} (h : r ∈ rows) :
    r.length ≤ rowMax initial rows := by
  induction rows generalizing initial with
  | nil => simp at h
  | cons row rows ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_max_right ..).trans (rowMax_initial_le (max initial r.length) rows)
    · exact ih h

private theorem inputRows_lens {n k : ℕ} (L : Fin n → Finset (Fin k)) (v : Fin n) :
    ∃ row ∈ inputRows L, row.length = (L v).card := by
  refine ⟨_, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
  simp

private theorem decoded_bounds {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m : ℕ → ℕ} (h : DecodedLayout G L D m) :
    1 ≤ m 19 ∧ m 19 ≤ max 1 k ∧ m 19 ≤ inputCost (instanceWords G L D) + 1 ∧
    m 23 ≤ n ∧ m 23 = maxBag D.bag ∧ ∀ v, (L v).card ≤ m 19 := by
  rw [h.radix, h.maxBagSize]
  refine ⟨rowMax_initial_le .., rowMax_le (le_max_left ..) ?_, rowMax_le (by omega) ?_,
    rowMax_le (Nat.zero_le _) ?_, ?_, ?_⟩
  · intro row hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    simp only [List.length_map, Finset.length_sort]
    exact (Finset.card_le_univ _).trans (by simp)
  · intro row hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    simp only [List.length_map, Finset.length_sort]
    have h₁ : (listCode L).length ≤ (instanceWords G L D).length := by simp [instanceWords]; omega
    exact (list_card_le_codeLength L v).trans (h₁.trans ((inputLength_le _).trans (Nat.le_succ _)))
  · intro row hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    simpa using (Finset.card_le_univ (D.bag v))
  · simp [rowMax, bagRows, maxBag, List.foldl_map]
  · intro v
    obtain ⟨r, hr, hs⟩ := inputRows_lens L v
    exact hs ▸ rowMax_ge hr

private theorem decoded_capacity {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m : ℕ → ℕ} (h : DecodedLayout G L D m) :
    (↑(m 19 ^ m 23) : ℝ) ≤ (inputCost (instanceWords G L D) + 1 : ℕ) * widthFactor k D.width := by
  obtain ⟨ha, hk, hsz, _, hM, _⟩ := decoded_bounds h
  change _ ≤ (↑(inputCost (instanceWords G L D) + 1 : ℕ) : ℝ) *
    widthFactor k ((maxBag D.bag : ℤ) - 1)
  rw [widthFactor_nat, ← Nat.cast_mul]
  exact_mod_cast (show m 19 ^ m 23 ≤ (inputCost (instanceWords G L D) + 1) *
    (max 1 k) ^ (maxBag D.bag - 1) from by
      rw [hM]
      cases hm : maxBag D.bag with
      | zero => simp
      | succ m =>
        simp only [pow_succ', Nat.succ_sub_one]
        exact Nat.mul_le_mul hsz (Nat.pow_le_pow_left hk _))


private def neighborBody : List Basic :=
  [.load 51 45, .load 52 46, .add 51 51 52, .sub 51 51 3,
    .add 48 48 51, .const 52 59, .add 52 52 51, .store 52 47,
    .add 45 45 3, .add 46 46 3, .add 47 47 3, .sub 50 50 3]

open RAMLib in
private def neighborLoop : Stmt := .whileNz 2 50 (linearCode neighborBody)

private def neighborHit (adj active : ℕ) : ℕ := adj + active - 1

private structure NeighborStepPost (before after : ℕ → ℕ) (adj active : ℕ) : Prop where
  adjacencyPtr : after 45 = before 45 + 1
  activePtr : after 46 = before 46 + 1
  nextIndex : after 47 = before 47 + 1
  degree : after 48 = before 48 + neighborHit adj active
  remaining : after 50 = before 50 - 1
  last : after 60 = if neighborHit adj active = 1 then before 47 else before 60
  frame : ∀ i, i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 50 → i ≠ 51 → i ≠ 52 →
    i ≠ 59 → i ≠ 60 → after i = before i

open MinrankTW RAMLib in
private theorem exec_neighborBody {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} {adj active : ℕ}
    (hc : Contains P base (linearCode neighborBody)) (hB : 64 ≤ B) (ho : m 3 = 1)
    (hLoA : 64 ≤ m 45) (hLoS : 64 ≤ m 46) (hA : m 45 ≤ B) (hS : m 46 ≤ B)
    (hI : m 47 ≤ B) (hC : m 48 ≤ B) (hR : m 50 ≤ B)
    (ha : m (m 45) = adj) (hs : m (m 46) = active) (haB : adj ≤ 1) (hsB : active ≤ 1) :
    ∃ out, Exec P base (linearCode neighborBody).len B m out 12 ∧ NeighborStepPost m out adj active := by
  have hne : m 46 ≠ 51 := by omega
  have hh : neighborHit adj active ≤ 1 := by unfold neighborHit; omega
  have hHit : neighborHit adj active = 0 ∨ neighborHit adj active = 1 := by omega
  rcases hHit with ht | ht
  all_goals
    have hv : adj + active - 1 = _ := ht
    have safe : linearSafe B m neighborBody := by
      simp [neighborBody, linearSafe, Basic.safe, Basic.effect, ha, hs, ho, hne, hv] <;> omega
    let out := neighborBody.foldl Basic.effect m
    have he := exec_linear neighborBody hc safe
    refine ⟨out, he, ?_⟩
    constructor
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv]
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv]
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv]
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv, ht]
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv]
    · simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv, ht]
    · intro i h45 h46 h47 h48 h50 h51 h52 h59 h60
      simp [out, neighborBody, Basic.effect, ha, hs, ho, hne, hv, h45, h46, h47, h48, h50, h51, h52, h59, h60]

private def lastNeighbor : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | i, cur, a :: as, s :: ss => lastNeighbor (i+1)
      (if neighborHit a s = 1 then i else cur) as ss
  | _, cur, _, _ => cur

private structure NeighborPost (before after : ℕ → ℕ) (a s : List ℕ) : Prop where
  count : after 50 = 0
  degree : after 48 = before 48 + (List.zipWith neighborHit a s).sum
  last : after 60 = lastNeighbor (before 47) (before 60) a s
  frame : ∀ i, i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 50 → i ≠ 51 → i ≠ 52 →
    i ≠ 59 → i ≠ 60 → after i = before i

open MinrankTW RAMLib in
private theorem exec_neighborLoop {P : List Instr} {base B : ℕ} (hc : Contains P base neighborLoop)
    (hcode : base + neighborLoop.len ≤ B) (hB : 64 ≤ B) (m : ℕ → ℕ) (adj active : List ℕ)
    (hz : m 2 = 0) (ho : m 3 = 1) (hcnt : m 50 = adj.length) (hsize : adj.length = active.length)
    (hAlo : 64 ≤ m 45) (hSlo : 64 ≤ m 46) (hA : m 45 + adj.length ≤ B)
    (hS : m 46 + adj.length ≤ B) (hIdx : m 47 + adj.length ≤ B) (hDeg : m 48 + adj.length ≤ B)
    (hAdj : readSlice m (m 45) adj) (hActive : readSlice m (m 46) active)
    (hABit : ∀ a ∈ adj, a ≤ 1) (hSBit : ∀ s ∈ active, s ≤ 1) :
    ∃ out, Exec P base neighborLoop.len B m out (14*adj.length+1) ∧ NeighborPost m out adj active := by
  have hpc : base + 2 + (linearCode neighborBody).len ≤ B := hcode
  induction adj generalizing m active with
  | nil =>
    exact ⟨m, Exec.whileNz_exit hc (by omega) hpc (by simpa using hcnt),
      by constructor <;> simp_all [lastNeighbor]⟩
  | cons a adj ih =>
    cases active with
    | nil => simp at hsize
    | cons s active =>
      simp only [List.length_cons] at hcnt hsize hA hS hIdx hDeg
      have ha : m (m 45) = a := by simpa using hAdj 0 (by simp)
      have hs : m (m 46) = s := by simpa using hActive 0 (by simp)
      have hA₁ := hABit a List.mem_cons_self
      have hS₁ := hSBit s List.mem_cons_self
      have hhit : neighborHit a s ≤ 1 := by unfold neighborHit; omega
      obtain ⟨mid, he, post⟩ := exec_neighborBody hc.whileNz_body hB ho hAlo hSlo
        (by omega) (by omega) (by omega) (by omega) (by omega) ha hs hA₁ hS₁
      have hF (i : ℕ) (hi : i < 45 ∨ 64 ≤ i) : mid i = m i :=
        post.frame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have midZ : mid 2 = 0 := (hF 2 (by omega)).trans hz
      have midO : mid 3 = 1 := (hF 3 (by omega)).trans ho
      have hn : mid 50 = adj.length := by rw [post.remaining, hcnt, Nat.add_sub_cancel]
      have tailSlice {ptr ptr' : ℕ} {h : ℕ} {t : List ℕ} (hlo : 64 ≤ ptr) (hptr : ptr' = ptr+1)
          (hr : readSlice m ptr (h :: t)) : readSlice mid ptr' t := by
        intro i hi
        rw [hptr, hF _ (by omega), Nat.add_assoc, Nat.add_comm 1 i, hr _ (by simpa using hi)]
        rfl
      obtain ⟨out, he', post'⟩ := ih mid active midZ midO hn (by omega)
        (by rw [post.adjacencyPtr]; omega) (by rw [post.activePtr]; omega)
        (by rw [post.adjacencyPtr]; omega) (by rw [post.activePtr]; omega)
        (by rw [post.nextIndex]; omega) (by rw [post.degree]; omega)
        (tailSlice hAlo post.adjacencyPtr hAdj) (tailSlice hSlo post.activePtr hActive)
        (fun q hq => hABit q (List.mem_cons_of_mem _ hq)) (fun q hq => hSBit q (List.mem_cons_of_mem _ hq))
      have hx := Exec.whileNz_step hc (by omega) (by omega) hpc (by omega) (by omega) midZ he he'
      refine ⟨out, ?_, post'.count, ?_, ?_, ?_⟩
      · simpa [neighborLoop, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx
      · rw [post'.degree, post.degree]
        simp [Nat.add_assoc]
      · rw [post'.last, post.nextIndex, post.last]
        rfl
      · intro i h45 h46 h47 h48 h50 h51 h52 h59 h60
        rw [post'.frame i h45 h46 h47 h48 h50 h51 h52 h59 h60, post.frame i h45 h46 h47 h48 h50 h51 h52 h59 h60]

private theorem bounded_digits_injective {a : ℕ} (ha : 0 < a) (xs ys : List ℕ)
    (hlen : xs.length = ys.length) (hx : ∀ d ∈ xs, d < a) (hy : ∀ d ∈ ys, d < a)
    (hcode : Nat.ofDigits a xs = Nat.ofDigits a ys) : xs = ys := by
  by_cases hpos : 1 < a
  · exact Nat.ofDigits_inj_of_len_eq hpos hlen hx hy hcode
  · have he : a = 1 := by omega
    subst a
    have hr (l : List ℕ) (hl : ∀ d ∈ l, d < 1) : l = List.replicate l.length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun d hd => by have := hl d hd; omega⟩
    rw [hr xs hx, hr ys hy, hlen]

private theorem enumeratedDigits_bijection {a m : ℕ} (ha : 0 < a) (ds : List ℕ)
    (hL : ds.length = m) (hd : ∀ d ∈ ds, d < a) :
    ∃! i, i < a^m ∧ enumeratedDigits a m i = ds := by
  let i := Nat.ofDigits a ds
  have hlt : i < a^m := by rw [← hL]; exact digits_code_lt ha _ hd
  have spec := enumeratedDigits_spec ha m i
  refine ⟨i, ⟨hlt, bounded_digits_injective ha _ _ (spec.1.trans hL.symm) spec.2.1 hd ?_⟩, ?_⟩
  · exact spec.2.2.trans (Nat.mod_eq_of_lt hlt)
  · rintro j ⟨hj, hmatch⟩
    have h := (enumeratedDigits_spec ha m j).2.2
    rw [hmatch, Nat.mod_eq_of_lt hj] at h
    exact h.symm

private def validDigits {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n))
    (digits : List ℕ) : Prop :=
  digits.length = X.card ∧ ∀ i : Fin X.card,
    digits.getD i.val 0 < (L (X.orderIsoOfFin rfl i)).card

private theorem validDigits_stateDigits {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) : validDigits L X (stateDigits f) := by
  refine ⟨List.length_ofFn, fun i => ?_⟩
  simp [stateDigits]

private theorem exists_stateDigits {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    {ds : List ℕ} (hd : validDigits L X ds) : ∃ f : BagState L X, stateDigits f = ds := by
  let f (v : X) : {c : Fin k // c ∈ L v} :=
    let i := (X.orderIsoOfFin rfl).symm v
    let c := (L v).orderIsoOfFin rfl
    c ⟨ds.getD i.val 0, by simpa [i] using hd.2 i⟩
  refine ⟨f, List.ext_getElem ?_ ?_⟩
  · simpa [stateDigits] using hd.1.symm
  · intro i hl hr
    simp only [stateDigits, List.getElem_ofFn]
    let j : Fin X.card := ⟨i, by simpa [stateDigits] using hl⟩
    change (((L (X.orderIsoOfFin rfl j)).orderIsoOfFin rfl).symm (f _)).val = _
    simp only [f, OrderIso.symm_apply_apply]
    exact List.getD_eq_getElem _ _ hr

private noncomputable def denseTable {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (a : ℕ) (P : Finset (BagState L X)) : Array Bool :=
  markAddresses (Array.replicate (a^X.card) false) (P.toList.map (stateAddress a))

private theorem denseTable_spec {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    {a : ℕ} (ha : 1 ≤ a) (hb : ∀ v ∈ X, (L v).card ≤ a)
    (P : Finset (BagState L X)) (q : BagState L X) :
    (denseTable a P)[stateAddress a q]? = some true ↔ q ∈ P := by
  have hidx : stateAddress a q < (Array.replicate (a^X.card) false).size := by
    simpa using stateAddress_lt ha hb q
  unfold denseTable
  rw [markAddresses_spec _ _ hidx]
  simp only [Array.size_replicate] at hidx
  simp [hidx, (stateAddress_injective ha hb).eq_iff]

private theorem denseTable_spec' {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    {a : ℕ} {i : ℕ} (hi : i < a^X.card)
    (P : Finset (BagState L X)) : (denseTable a P)[i]? = some true ↔ ∃ f ∈ P, stateAddress a f = i := by
  unfold denseTable
  have hidx : i < (Array.replicate (a^X.card) false).size := by simpa
  rw [markAddresses_spec _ _ hidx]
  simp [hi]

private theorem projectTable_toArray {n k : ℕ} {L : Fin n → Finset (Fin k)}
    {X Y : Finset (Fin n)} {a : ℕ} (ha : 1 ≤ a) (hb : ∀ v ∈ X ∩ Y, (L v).card ≤ a)
    (P : Finset (BagState L X)) (q : BagState L Y) :
    (denseTable a (projectTable (Y := Y) P))[stateAddress (X := X ∩ Y) a (restrictState Finset.inter_subset_right q)]? = some true ↔
      ∃ f ∈ P, agree f q := by
  rw [denseTable_spec ha hb]
  simp only [projectTable, Finset.mem_image, agree_iff_restrict]

private def readColorSetup : List Basic :=
  [.add 50 42 44, .load 51 50, .add 52 18 51, .load 53 52, .load 54 53,
    .add 50 43 44, .load 55 50, .sub 56 54 55]

private def readColorInvalid : List Basic := [.const 57 0, .const 58 0]
private def readColorValid : List Basic := [.add 50 53 55, .add 50 50 3, .load 57 50, .const 58 1]

open RAMLib in
private def readColor : Stmt :=
  .seq (linearCode readColorSetup) (.ifZero 2 56 (linearCode readColorInvalid) (linearCode readColorValid))

private structure ReadColorPre (m : ℕ → ℕ) (B bagPtr rankPtr idx v listPtr : ℕ) (colors : List ℕ) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  bag : m 42 = bagPtr
  ranks : m 43 = rankPtr
  index : m 44 = idx
  bagWord : m (bagPtr+idx) = v
  listPointer : m (m 18+v) = listPtr
  upper : listPtr + 1 + colors.length ≤ B
  lengthWord : m listPtr = colors.length
  words : readSlice m (listPtr+1) colors
  wordBound : ∀ c ∈ colors, c ≤ B
  inputLow : 64 ≤ bagPtr ∧ 64 ≤ rankPtr ∧ 64 ≤ m 18 ∧ 64 ≤ listPtr
  inputHigh : bagPtr+idx ≤ B ∧ rankPtr+idx ≤ B ∧ m 18+v ≤ B ∧ m (rankPtr+idx) ≤ B

private structure ReadColorPost (before after : ℕ → ℕ) (rankPtr idx : ℕ) (colors : List ℕ) : Prop where
  valid : after 58 = if before (rankPtr+idx) < colors.length then 1 else 0
  value : after 57 = if before (rankPtr+idx) < colors.length then colors.getD (before (rankPtr+idx)) 0 else 0
  frame : ∀ i, i < 50 ∨ 59 ≤ i → after i = before i

set_option maxHeartbeats 800000 in
open MinrankTW RAMLib in
private theorem exec_readColor {P : List Instr} {base B : ℕ} {m : ℕ → ℕ}
    {bagPtr rankPtr idx v listPtr : ℕ} {colors : List ℕ} (hc : Contains P base readColor)
    (hcode : base + readColor.len ≤ B) (hB : 64 ≤ B) (hf : ReadColorPre m B bagPtr rankPtr idx v listPtr colors) :
    ∃ out t, t ≤ 14 ∧ Exec P base readColor.len B m out t ∧ ReadColorPost m out rankPtr idx colors := by
  let rank := m (rankPtr+idx)
  have hB₁ : bagPtr + idx ≠ 50 := by have := hf.inputLow.1; omega
  have hB₂ (i : ℕ) (hi : i < 59) : m 18 + v ≠ i := by have := hf.inputLow.2.2.1; omega
  have hB₃ (i : ℕ) (hi : i < 59) : listPtr ≠ i := by have := hf.inputLow.2.2.2; omega
  have hB₄ (i : ℕ) (hi : i < 59) : rankPtr+idx ≠ i := by have := hf.inputLow.2.1; omega
  have hHi := hf.inputHigh
  rcases hHi with ⟨hBag, hRankAddr, hAddr, hRank⟩
  have hb := hf.upper
  have hs : linearSafe B m readColorSetup := by
    simp [linearSafe, readColorSetup, Basic.safe, Basic.effect, hf.bag, hf.ranks, hf.index, hf.bagWord,
      hf.listPointer, hf.lengthWord, hB₁, hB₂, hB₃, hB₄] <;> omega
  let mid := readColorSetup.foldl Basic.effect m
  have hex := exec_linear readColorSetup hc.seq_left hs
  have h53 : mid 53 = listPtr := by
    simp [mid, readColorSetup, Basic.effect, hf.bag, hf.index, hf.bagWord, hf.listPointer, hB₁, hB₂]
  have h55 : mid 55 = rank := by simp [mid, rank, readColorSetup, Basic.effect, hf.ranks, hf.index, hB₄]
  have h56 : mid 56 = colors.length - rank := by
    simp [mid, rank, readColorSetup, Basic.effect, hf.bag, hf.index, hf.ranks, hf.bagWord, hf.listPointer,
      hf.lengthWord, hB₁, hB₂, hB₃, hB₄]
  have hframe (i : ℕ) (hi : i < 50 ∨ 57 ≤ i) : mid i = m i := by
    simp [mid, readColorSetup, Basic.effect, show i ≠ 50 by omega, show i ≠ 51 by omega,
      show i ≠ 52 by omega, show i ≠ 53 by omega, show i ≠ 54 by omega,
      show i ≠ 55 by omega, show i ≠ 56 by omega]
  have h3 := (hframe 3 (by decide)).trans hf.one
  have hcCond := hc.seq_right
  have hCondAddr : base + (linearCode readColorSetup).len + 2 + (linearCode readColorValid).len +
      (linearCode readColorInvalid).len ≤ B := by
    change base + ((linearCode readColorSetup).len + (2 + (linearCode readColorValid).len +
      (linearCode readColorInvalid).len)) ≤ B at hcode
    omega
  by_cases hValid : m (rankPtr+idx) < colors.length
  · have hread : mid (listPtr + rank + 1) = colors.getD rank 0 := by
      rw [hframe _ (Or.inr (by have := hf.inputLow.2.2.2; omega)), show listPtr + rank + 1 = listPtr + 1 + rank by omega]
      exact hf.words rank hValid
    have hval : colors[rank]?.getD 0 ≤ B := hf.wordBound _ (by change colors.getD rank 0 ∈ colors; rw [List.getD_eq_getElem _ _ hValid]; exact List.getElem_mem hValid)
    have hne : listPtr + rank + 1 ≠ 50 := by have := hf.inputLow.2.2.2; omega
    have safe : linearSafe B mid readColorValid := by
      simp [linearSafe, readColorValid, Basic.safe, Basic.effect, h53, h55, h3, hne, hread] <;> omega
    let out := readColorValid.foldl Basic.effect mid
    have ho : out 2 = 0 := by simp [out, readColorValid, Basic.effect, hframe, hf.zero]
    have ex := Exec.ifZero_false hcCond (by omega) (by omega) hCondAddr (by rw [h56]; omega)
      (by rw [h56]; omega) ho (exec_linear readColorValid hcCond.ifZero_else safe)
    refine ⟨out, _, by decide, hex.seq ex, ?_, ?_, ?_⟩
    · simp [out, readColorValid, Basic.effect, hValid, rank]
    · simp [out, readColorValid, Basic.effect, h53, h55, h3, hne, hread, hValid, rank]
    · intro i hi
      simp [out, readColorValid, Basic.effect, show i ≠ 50 by omega, show i ≠ 57 by omega,
        show i ≠ 58 by omega, hframe i (by omega)]
  · have safe : linearSafe B mid readColorInvalid := by simp [linearSafe, readColorInvalid, Basic.safe]; omega
    let out := readColorInvalid.foldl Basic.effect mid
    have ex := Exec.ifZero_true hcCond (by omega) (by omega) (by rw [h56]; omega)
      (exec_linear readColorInvalid hcCond.ifZero_then safe)
    refine ⟨out, _, by decide, hex.seq ex, ?_, ?_, ?_⟩
    · simp [out, readColorInvalid, Basic.effect, hValid, rank]
    · simp [out, readColorInvalid, Basic.effect, hValid, rank]
    · intro i hi
      simp [out, readColorInvalid, Basic.effect, show i ≠ 57 by omega, show i ≠ 58 by omega, hframe i (by omega)]

private def adjRow {b : ℕ} (T : GraphInput b) (i : Fin b) : List ℕ :=
  (List.finRange b).map fun j => if T.graph.Adj i j then 1 else 0

private def activeRow {b : ℕ} (S : Finset (Fin b)) : List ℕ :=
  (List.finRange b).map fun j => if j ∈ S then 1 else 0

private theorem zipWith_neighborHit {b : ℕ} (T : GraphInput b) (S : Finset (Fin b)) (i : Fin b) :
    List.zipWith neighborHit (adjRow T i) (activeRow S) =
      (List.finRange b).map (fun j => if j ∈ S ∧ T.graph.Adj i j then 1 else 0) := by
  simp only [adjRow, activeRow, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro j _
  by_cases ha : T.graph.Adj i j <;> by_cases hs : j ∈ S <;> simp [neighborHit, ha, hs]

private theorem neighborCount {b : ℕ} (T : GraphInput b) (S : Finset (Fin b)) (i : Fin b) :
    (List.zipWith neighborHit (adjRow T i) (activeRow S)).sum = (S.filter (T.graph.Adj i)).card := by
  rw [zipWith_neighborHit]
  classical
  have aux (ls : List (Fin b)) :
      (ls.map (fun j => if j ∈ S ∧ T.graph.Adj i j then (1 : ℕ) else 0)).sum =
      (ls.filter (fun j => decide (j ∈ S ∧ T.graph.Adj i j))).length := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      by_cases h : a ∈ S ∧ T.graph.Adj i a <;> simp [h, ih, Nat.add_comm]
  rw [aux]
  let ls := (List.finRange b).filter (fun j => decide (j ∈ S ∧ T.graph.Adj i j))
  have he : ls.toFinset = S.filter (T.graph.Adj i) := by
    ext j
    simp [ls]
  rw [← he, List.toFinset_card_of_nodup]
  exact (List.nodup_finRange _).filter _

private theorem lastNeighbor_of_unique {b : ℕ} {T : GraphInput b} {S : Finset (Fin b)} {i p : Fin b}
    (hp : p ∈ S) (he : T.graph.Adj i p) (huniq : ∀ j ∈ S, T.graph.Adj i j → j = p)
    (start : ℕ) : lastNeighbor 0 start (adjRow T i) (activeRow S) = p.val := by
  let A (j : Fin b) : ℕ := if T.graph.Adj i j then 1 else 0
  let H (j : Fin b) : ℕ := if j ∈ S then 1 else 0
  have hit (j : Fin b) : neighborHit (A j) (H j) = 1 ↔ j = p := by
    by_cases ha : T.graph.Adj i j <;> by_cases hs : j ∈ S
    · obtain rfl := huniq j hs ha
      simp [A, H, neighborHit, he, hp]
    · simp [A, H, neighborHit, ha, hs, show j ≠ p by rintro rfl; exact hs hp]
    · simp [A, H, neighborHit, ha, hs, show j ≠ p by rintro rfl; exact ha he]
    · simp [A, H, neighborHit, ha, hs, show j ≠ p by rintro rfl; exact hs hp]
  have scan (ls : List (Fin b)) (offset cur : ℕ)
      (hindex : ∀ j (hj : j < ls.length), ls[j].val = offset+j) :
      lastNeighbor offset cur (ls.map A) (ls.map H) = if p ∈ ls then p.val else cur := by
    induction ls generalizing offset cur with
    | nil => simp [lastNeighbor]
    | cons j ls ih =>
      simp only [List.map_cons, lastNeighbor, hit]
      have hNext (l : ℕ) (hl : l < ls.length) : ls[l].val = offset+1+l := by
        have h := hindex (l+1) (by simp; omega)
        change ls[l].val = offset+(l+1) at h
        omega
      rw [ih (offset+1) _ hNext]
      by_cases hn : j = p
      · have hoff : offset = j.val := (hindex 0 (by simp)).symm
        subst j
        simp [hoff]
      · simp [hn, Ne.symm hn]
  exact (scan (List.finRange b) 0 start (by simp)).trans (by simp)

private def dpSpaceLimit (x : List ℕ) (fixed : ℕ) : ℕ :=
  2 ^ ((inputCost x + 1)^2 + 16 * (inputCost x + 1) + fixed + 128)

private theorem dpSpaceLimit_base (x : List ℕ) (fixed : ℕ) :
    max (64 + 4*x.length + fixed) (2^inputCost x) ≤ dpSpaceLimit x fixed := by
  unfold dpSpaceLimit
  have hlen := inputLength_le x
  refine max_le ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 64 + 4*x.length + fixed ≤ (inputCost x + 1)^2 + 16*(inputCost x + 1) + fixed + 128 := by omega
  exact hm.trans ((Nat.lt_two_pow_self).le)

private theorem dpSpaceLimit_log (x : List ℕ) (fixed : ℕ) :
    (MinrankTW.logLen (dpSpaceLimit x fixed) : ℝ) ≤ polynomial (fixed + 147) 2 x := by
  unfold dpSpaceLimit MinrankTW.logLen polynomial
  rw [Nat.size_pow]
  push_cast
  let N : ℝ := (inputCost x : ℝ) + 1
  change N^2 + 16*N + (fixed : ℝ) + 128 + 1 + 1 ≤ ((fixed : ℝ) + 147) * N^2
  have hN : 1 ≤ N := by dsimp [N]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs : N ≤ N^2 := by nlinarith
  have hN2 : 1 ≤ N^2 := hN.trans hs
  have hf := mul_le_mul_of_nonneg_left hN2 (Nat.cast_nonneg (α := ℝ) fixed)
  linarith

set_option maxHeartbeats 800000 in
private theorem dpSpaceLimit_arrays (x : List ℕ) (fixed b n a m : ℕ)
    (hb : b ≤ inputCost x) (hn : n ≤ inputCost x) (ha : a ≤ inputCost x + 1) (hm : m ≤ n) :
    64 + x.length + 16*(n+b+1) + (b+4)*a^m ≤ dpSpaceLimit x fixed := by
  let N := inputCost x + 1
  have hN : N ≤ 2^N := (Nat.lt_two_pow_self).le
  have hlen := inputLength_le x
  have hrow : a^m ≤ 2^(N^2) := by
    calc
      _ ≤ (2^N)^m := Nat.pow_le_pow_left (ha.trans hN) _
      _ = 2^(N*m) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        rw [pow_two]; exact Nat.mul_le_mul_left _ (by dsimp [N]; omega))
  have hrest : 64 + x.length + 16*(n+b+1) ≤ 2^(16*N+127) := by
    calc
      _ ≤ 4 * (16*N+125) := by dsimp [N]; omega
      _ ≤ 4 * 2^(16*N+125) := Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le)
      _ = 2^(16*N+127) := by
        have e : 2 + (16*N+125) = 16*N+127 := by omega
        exact (pow_add (2 : ℕ) 2 (16*N+125)).symm.trans (congrArg (fun p : ℕ => (2 : ℕ)^p) e)
  have hcoef : b+4 ≤ 2^(N+4) := (show b+4 ≤ N+4 by dsimp [N]; omega).trans ((Nat.lt_two_pow_self).le)
  have htable : (b+4)*a^m ≤ 2^(N^2+16*N+127) := by
    calc
      _ ≤ 2^(N+4)*2^(N^2) := Nat.mul_le_mul hcoef hrow
      _ = 2^(N+4+N^2) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpad : 2^(16*N+127) ≤ 2^(N^2+16*N+127) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(N^2+16*N+127) + 2^(N^2+16*N+127) := Nat.add_le_add (hrest.trans hpad) htable
    _ = 2^(N^2+16*N+127) * 2 := (Nat.mul_two _).symm
    _ = 2^(N^2+16*N+128) := by
      let exponent := N^2+16*N+127
      change 2^exponent * 2 = 2^(exponent+1)
      exact (pow_succ (2 : ℕ) exponent).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change _ ≤ N^2+16*N+fixed+128; omega)

/-- Expressions for address arithmetic. Registers below 25 hold the decoded layout,
while temporary registers are allocated in a disjoint interval. Indirect reads use
addresses above that interval. -/
private inductive AddrExpr where
  | lit (v : ℕ)
  | reg (r : ℕ)
  | add (x y : AddrExpr)
  | sub (x y : AddrExpr)
  | read (a : AddrExpr)

private def AddrExpr.eval (m : ℕ → ℕ) : AddrExpr → ℕ
  | .lit v => v
  | .reg r => m r
  | .add x y => x.eval m + y.eval m
  | .sub x y => x.eval m - y.eval m
  | .read a => m (a.eval m)

private def AddrExpr.compile (dst : ℕ) : AddrExpr → List Basic
  | .lit v => [.const dst v]
  | .reg r => [.add dst r 2]
  | .add x y => x.compile dst ++ y.compile (dst+1) ++ [.add dst dst (dst+1)]
  | .sub x y => x.compile dst ++ y.compile (dst+1) ++ [.sub dst dst (dst+1)]
  | .read a => a.compile dst ++ [.load dst dst]

private def AddrExpr.depth : AddrExpr → ℕ
  | .lit _ | .reg _ => 1
  | .add x y | .sub x y => max x.depth (1 + y.depth)
  | .read a => a.depth

private def AddrExpr.bounds (m : ℕ → ℕ) (B : ℕ) : AddrExpr → Prop
  | .lit v => v ≤ B
  | .reg r => r < 25 ∧ m r ≤ B
  | .add x y => x.bounds m B ∧ y.bounds m B ∧ x.eval m + y.eval m ≤ B
  | .sub x y => x.bounds m B ∧ y.bounds m B
  | .read a => a.bounds m B ∧ 64 ≤ a.eval m ∧ m (a.eval m) ≤ B

private theorem AddrExpr.eval_le {m : ℕ → ℕ} {B : ℕ} (e : AddrExpr) (hb : e.bounds m B) :
    e.eval m ≤ B := by
  cases e with
  | lit => exact hb
  | reg => exact hb.2
  | add => exact hb.2.2
  | sub x y => exact (Nat.sub_le ..).trans (eval_le x hb.1)
  | read => exact hb.2.2

private theorem AddrExpr.congr {m n : ℕ → ℕ} {B : ℕ} (e : AddrExpr) (hb : e.bounds m B)
    (h : ∀ i, i < 25 ∨ 64 ≤ i → n i = m i) : e.eval n = e.eval m ∧ e.bounds n B := by
  induction e with
  | lit => exact ⟨rfl, hb⟩
  | reg r => exact ⟨h r (Or.inl hb.1), hb.1, by rw [h r (Or.inl hb.1)]; exact hb.2⟩
  | add x y ihx ihy =>
    obtain ⟨he, hh⟩ := ihx hb.1
    obtain ⟨he', hh'⟩ := ihy hb.2.1
    exact ⟨by simp [eval, he, he'], hh, hh', by rw [he, he']; exact hb.2.2⟩
  | sub x y ihx ihy =>
    obtain ⟨he, hh⟩ := ihx hb.1
    obtain ⟨he', hh'⟩ := ihy hb.2
    exact ⟨by simp [eval, he, he'], hh, hh'⟩
  | read a ih =>
    obtain ⟨he, hh⟩ := ih hb.1
    exact ⟨by simp [eval, he, h _ (Or.inr hb.2.1)], hh, by rw [he]; exact hb.2.1,
      by rw [he, h _ (Or.inr hb.2.1)]; exact hb.2.2⟩

private theorem linearSafe_append (B : ℕ) (m : ℕ → ℕ) (xs ys : List Basic) :
    linearSafe B m (xs ++ ys) ↔ linearSafe B m xs ∧ linearSafe B (xs.foldl Basic.effect m) ys := by
  induction xs generalizing m with
  | nil => simp [linearSafe]
  | cons x xs ih => simp [linearSafe, ih, and_assoc]

private theorem AddrExpr.compile_spec (e : AddrExpr) (m : ℕ → ℕ) {B dst : ℕ}
    (hlo : 25 ≤ dst) (hhi : dst+e.depth ≤ 64) (hB : 64 ≤ B) (hz : m 2 = 0) (hb : e.bounds m B) :
    linearSafe B m (e.compile dst) ∧
    let out := (e.compile dst).foldl Basic.effect m
    out dst = e.eval m ∧ ∀ i, i < dst ∨ dst+e.depth ≤ i → out i = m i := by
  induction e generalizing m dst with
  | lit v =>
    refine ⟨⟨by exact ⟨by omega, hb⟩, trivial⟩, ?_, ?_⟩
    · simp [compile, Basic.effect, eval]
    · intro i hi
      simp [compile, Basic.effect, show i ≠ dst by change i < dst ∨ dst+1 ≤ i at hi; omega]
  | reg r =>
    have hr : r < 25 := hb.1
    refine ⟨⟨by exact ⟨by omega, by omega, by omega, hb.2, by omega⟩, trivial⟩, ?_, ?_⟩
    · simp [compile, Basic.effect, eval, hz]
    · intro i hi
      simp [compile, Basic.effect, show i ≠ dst by change i < dst ∨ dst+1 ≤ i at hi; omega]
  | add x y ihx ihy | sub x y ihx ihy =>
    simp only [depth] at hhi
    have hx : dst+x.depth ≤ 64 := by omega
    have hy : dst+1+y.depth ≤ 64 := by omega
    obtain ⟨safeX, eqX, fx⟩ := ihx m hlo hx hz hb.1
    let mx := (x.compile dst).foldl Basic.effect m
    have hY : y.bounds m B := by first | exact hb.2.1 | exact hb.2
    have ⟨eqY', hY'⟩ := y.congr hY (fun i hi => fx i (by omega))
    have mz : mx 2 = 0 := (fx 2 (Or.inl (by omega))).trans hz
    obtain ⟨safeY, eqY, fy⟩ := ihy mx (by omega) hy mz hY'
    let my := (y.compile (dst+1)).foldl Basic.effect mx
    have hXval : my dst = x.eval m := (fy dst (Or.inl (by omega))).trans eqX
    have hYval : my (dst+1) = y.eval m := eqY.trans eqY'
    have hXle := x.eval_le hb.1
    have hYle := y.eval_le hY
    simp only [compile, linearSafe_append, List.foldl_append, List.foldl_cons, List.foldl_nil, linearSafe, Basic.safe,
      Basic.effect, depth, eval]
    refine ⟨⟨⟨safeX, safeY⟩, ⟨by omega, by omega, by omega, hXval.trans_le hXle, hYval.trans_le hYle⟩, trivial⟩, ?_, ?_⟩
    · rw [Function.update_self]
      first | exact congrArg₂ (· + ·) hXval hYval | exact congrArg₂ (· - ·) hXval hYval
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact (fy i (by omega)).trans (fx i (by omega))
  | read a ih =>
    change dst + a.depth ≤ 64 at hhi
    obtain ⟨safeA, eqA, frameA⟩ := ih m hlo hhi hz hb.1
    let mid := (a.compile dst).foldl Basic.effect m
    have hval : mid (mid dst) = m (a.eval m) := by
      have he : mid dst = a.eval m := eqA
      rw [he]
      have ha64 : 64 ≤ a.eval m := hb.2.1
      exact frameA _ (Or.inr (by omega))
    simp only [compile, linearSafe_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      linearSafe, Basic.safe, Basic.effect, depth, eval]
    refine ⟨⟨safeA, ⟨by omega, by omega, eqA.trans_le (a.eval_le hb.1), hval.trans_le hb.2.2⟩, trivial⟩, ?_, ?_⟩
    · rw [Function.update_self]
      exact hval
    · intro i hi
      have hPos (q : AddrExpr) : 0 < q.depth := by
        induction q <;> simp [depth] <;> omega
      have hpos := hPos a
      rw [Function.update_of_ne (by omega), frameA _ hi]
open RAMLib in
private def heapStore (addr value : AddrExpr) : Stmt := linearCode
  (addr.compile 25 ++ value.compile 26 ++ [.store 25 26])

open MinrankTW RAMLib in
private theorem exec_heapStore {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} (addr value : AddrExpr)
    (hc : Contains P base (heapStore addr value)) (hz : m 2 = 0) (hB : 64 ≤ B)
    (ha : addr.bounds m B) (hv : value.bounds m B) (had : 25+addr.depth ≤ 64)
    (hvd : 26+value.depth ≤ 64) (hal : 64 ≤ addr.eval m) :
    ∃ out, Exec P base (heapStore addr value).len B m out (heapStore addr value).len ∧
      ∀ i, i < 25 ∨ 64 ≤ i → out i = Function.update m (addr.eval m) (value.eval m) i := by
  let mx := (addr.compile 25).foldl Basic.effect m
  obtain ⟨hs, he, hf⟩ := addr.compile_spec m (by decide) had hB hz ha
  have hmx (i : ℕ) (hi : i < 25 ∨ 64 ≤ i) : mx i = m i := hf i (by omega)
  obtain ⟨hve, hv'⟩ := value.congr hv hmx
  obtain ⟨ht, he', hf'⟩ := value.compile_spec mx (by decide) hvd hB ((hmx 2 (by decide)).trans hz) hv'
  let my := (value.compile 26).foldl Basic.effect mx
  have hDest : my 25 = addr.eval m := (hf' 25 (Or.inl (by decide))).trans he
  have hVal : my 26 = value.eval m := he'.trans hve
  have safe : linearSafe B m (addr.compile 25 ++ value.compile 26 ++ [.store 25 26]) := by
    rw [linearSafe_append, linearSafe_append, List.foldl_append]
    exact ⟨⟨hs, ht⟩, ⟨by exact ⟨by omega, by omega, hDest.trans_le (addr.eval_le ha), hVal.trans_le (value.eval_le hv)⟩, trivial⟩⟩
  let out := Function.update my (addr.eval m) (value.eval m)
  have hex := exec_linear _ hc safe
  refine ⟨out, ?_, ?_⟩
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Basic.effect, ← linearCode_len] at hex
    change Exec P base (heapStore addr value).len B m (Function.update my (my 25) (my 26))
      (heapStore addr value).len at hex
    rw [hDest, hVal] at hex
    exact hex
  · intro i hi
    by_cases h : i = addr.eval m
    · simp [out, h]
    · rw [Function.update_of_ne h]
      change Function.update my (addr.eval m) (value.eval m) i = _
      rw [Function.update_of_ne h]
      exact (hf' i (by omega)).trans (hmx i hi)

private def ObservableEq (m n : ℕ → ℕ) : Prop := ∀ i, i < 25 ∨ 64 ≤ i → m i = n i

private theorem ObservableEq.refl (m : ℕ → ℕ) : ObservableEq m m := fun _ _ => rfl
private theorem ObservableEq.symm {m n : ℕ → ℕ} (h : ObservableEq m n) : ObservableEq n m := fun i hi => (h i hi).symm
private theorem ObservableEq.trans {m n p : ℕ → ℕ} (h : ObservableEq m n) (h' : ObservableEq n p) :
    ObservableEq m p := fun i hi => (h i hi).trans (h' i hi)
private theorem ObservableEq.update {m n : ℕ → ℕ} (h : ObservableEq m n) (dst v : ℕ) :
    ObservableEq (Function.update m dst v) (Function.update n dst v) := by
  intro i hi
  by_cases he : i = dst
  · subst i; simp
  · simp [he, h i hi]

private inductive HeapStmt where
  | nop
  | put (a v : AddrExpr)
  | seq (x y : HeapStmt)
  | branch (e : AddrExpr) (t f : HeapStmt)
  | loop (e : AddrExpr) (body : HeapStmt)

open RAMLib in
private def HeapStmt.compile : HeapStmt → Stmt
  | .nop => .nop
  | .put a v => heapStore a v
  | .seq x y => .seq x.compile y.compile
  | .branch e t f => .seq (linearCode (e.compile 25)) (.ifZero 2 25 f.compile t.compile)
  | .loop e b =>
    let guard := linearCode (e.compile 25)
    .seq guard (.whileNz 2 25 (.seq b.compile guard))

private def TestAllowed (B : ℕ) (m : ℕ → ℕ) (e : AddrExpr) : Prop :=
  e.bounds m B ∧ 25+e.depth ≤ 64

private inductive HeapExec (B : ℕ) : HeapStmt → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop where
  | nop {m : ℕ → ℕ} : HeapExec B .nop m m 0
  | put {m : ℕ → ℕ} {a v : AddrExpr} (ha : TestAllowed B m a) (hv : v.bounds m B ∧ 26+v.depth ≤ 64)
      (low : 64 ≤ a.eval m) : HeapExec B (.put a v) m (Function.update m (a.eval m) (v.eval m))
        ((heapStore a v).len)
  | seq {x y : HeapStmt} {m mid out : ℕ → ℕ} {t u : ℕ} (hx : HeapExec B x m mid t)
      (hy : HeapExec B y mid out u) : HeapExec B (.seq x y) m out (t+u)
  | branch_true {e : AddrExpr} {yes no : HeapStmt} {m out : ℕ → ℕ} {t : ℕ}
      (h : TestAllowed B m e) (hnt : e.eval m ≠ 0) (hy : HeapExec B yes m out t) :
      HeapExec B (.branch e yes no) m out ((e.compile 25).length+1+t+1)
  | branch_false {e : AddrExpr} {yes no : HeapStmt} {m out : ℕ → ℕ} {t : ℕ}
      (h : TestAllowed B m e) (hnt : e.eval m = 0) (hn : HeapExec B no m out t) :
      HeapExec B (.branch e yes no) m out ((e.compile 25).length+1+t)
  | loop_exit {e : AddrExpr} {body : HeapStmt} {m : ℕ → ℕ}
      (h : TestAllowed B m e) (hz : e.eval m = 0) : HeapExec B (.loop e body) m m ((e.compile 25).length+1)
  | loop_step {e : AddrExpr} {body : HeapStmt} {m mid out : ℕ → ℕ} {t u : ℕ}
      (h : TestAllowed B m e) (hnz : e.eval m ≠ 0) (hb : HeapExec B body m mid t)
      (hr : HeapExec B (.loop e body) mid out u) :
      HeapExec B (.loop e body) m out ((e.compile 25).length+1+t+1+u)

private theorem HeapExec.preservesRegisters {B : ℕ} {s : HeapStmt} {m n : ℕ → ℕ} {t : ℕ}
    (h : HeapExec B s m n t) : ∀ i < 25, n i = m i := by
  induction h with
  | nop => simp
  | put ha hv hl => intro i hi; exact Function.update_of_ne (by omega) ..
  | seq _ _ ihx ihy => intro i hi; exact (ihy i hi).trans (ihx i hi)
  | branch_true _ _ _ ih | branch_false _ _ _ ih => exact ih
  | loop_exit => simp
  | loop_step _ _ _ _ ihx ihy => intro i hi; exact (ihy i hi).trans (ihx i hi)

open MinrankTW RAMLib in
private theorem exec_guard {P : List Instr} {base B : ℕ} {target m : ℕ → ℕ} {e : AddrExpr}
    (hc : Contains P base (linearCode (e.compile 25))) (hB : 64 ≤ B) (hz : m 2 = 0)
    (he : ObservableEq m target) (hq : TestAllowed B target e) :
    ∃ mid, Exec P base (linearCode (e.compile 25)).len B m mid (e.compile 25).length ∧
      mid 25 = e.eval target ∧ ObservableEq mid target := by
  obtain ⟨hval, hb⟩ := e.congr hq.1 he
  have hdepth := hq.2
  obtain ⟨hs, hv, hf⟩ := e.compile_spec m (by decide) hq.2 hB hz hb
  exact ⟨_, exec_linear _ hc hs, hv.trans hval, fun i hi => (hf i (by omega)).trans (he i hi)⟩
open MinrankTW RAMLib in
private def LoopReady (B : ℕ) (s : HeapStmt) (m out : ℕ → ℕ) (t : ℕ) : Prop :=
  match s with
  | .loop e b =>
    let w := Stmt.whileNz 2 25 (.seq b.compile (linearCode (e.compile 25)))
    ∀ (P : List Instr) (base : ℕ) (actual : ℕ → ℕ), Contains P base w → base+w.len ≤ B →
      ObservableEq actual m → actual 2 = 0 → actual 25 = e.eval m →
      ∃ res, Exec P base w.len B actual res (t - (e.compile 25).length) ∧ ObservableEq res out
  | _ => True

set_option maxHeartbeats 1000000 in
open MinrankTW RAMLib in
private theorem exec_heap {B : ℕ} {s : HeapStmt} {m out : ℕ → ℕ} {t : ℕ}
    (h : HeapExec B s m out t) (hB : 64 ≤ B) :
    (∀ (P : List Instr) (base : ℕ) (actual : ℕ → ℕ), Contains P base s.compile → base+s.compile.len ≤ B →
       ObservableEq actual m → actual 2 = 0 →
       ∃ res, Exec P base s.compile.len B actual res t ∧ ObservableEq res out) ∧ LoopReady B s m out t := by
  induction h with
  | nop => exact ⟨fun _ _ a _ _ ha _ => ⟨a, Exec.nop, ha⟩, trivial⟩
  | @put m a v ha hv low =>
    refine ⟨?_, trivial⟩
    intro P base actual hc _ hrel hz
    obtain ⟨ea, ha'⟩ := a.congr ha.1 hrel
    obtain ⟨ev, hv'⟩ := v.congr hv.1 hrel
    obtain ⟨res, he, hr⟩ := exec_heapStore a v hc hz hB ha' hv' ha.2 hv.2 (by rw [ea]; exact low)
    rw [ea, ev] at hr
    exact ⟨res, he, ObservableEq.trans hr (hrel.update _ _)⟩
  | @seq x y m mid out t u hx hy ihx ihy =>
    refine ⟨?_, trivial⟩
    intro P base actual hc hCap ha hz
    change base + (x.compile.len+y.compile.len) ≤ B at hCap
    obtain ⟨b, hb, hbm⟩ := ihx.1 P base actual hc.seq_left (by omega) ha hz
    have hbz : b 2 = 0 := (hbm 2 (by decide)).trans ((hx.preservesRegisters 2 (by decide)).trans ((ha 2 (by decide)).symm.trans hz))
    obtain ⟨res, he, hr⟩ := ihy.1 P (base+x.compile.len) b hc.seq_right (by omega) hbm hbz
    exact ⟨res, hb.seq he, hr⟩
  | @branch_true e yes no m out t ht hnt hy ih =>
    refine ⟨?_, trivial⟩
    intro P base actual hc hCap ha hz
    let guard := linearCode (e.compile 25)
    change base + ((linearCode (e.compile 25)).len + (2 + yes.compile.len + no.compile.len)) ≤ B at hCap
    obtain ⟨mid, hg, hval, hrel⟩ := exec_guard hc.seq_left hB hz ha ht
    have hmz : m 2 = 0 := (ha 2 (by decide)).symm.trans hz
    have hmidz : mid 2 = 0 := (hrel 2 (by decide)).trans hmz
    obtain ⟨res, hres, hrel'⟩ := ih.1 P _ mid hc.seq_right.ifZero_else (by omega) hrel hmidz
    have hresz : res 2 = 0 := (hrel' 2 (by decide)).trans ((hy.preservesRegisters 2 (by decide)).trans hmz)
    have hif := Exec.ifZero_false hc.seq_right (by omega) (by omega) (by omega)
      (hval.trans_ne hnt) (hval.trans_le (e.eval_le ht.1)) hresz hres
    refine ⟨res, ?_, hrel'⟩
    have hh := hg.seq hif
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hh
    exact hh
  | @branch_false e yes no m out t ht hnt hn ih =>
    refine ⟨?_, trivial⟩
    intro P base actual hc hCap ha hz
    let guard := linearCode (e.compile 25)
    change base + ((linearCode (e.compile 25)).len + (2 + yes.compile.len + no.compile.len)) ≤ B at hCap
    obtain ⟨mid, hg, hval, hrel⟩ := exec_guard hc.seq_left hB hz ha ht
    have hmz : m 2 = 0 := (ha 2 (by decide)).symm.trans hz
    have hmidz : mid 2 = 0 := (hrel 2 (by decide)).trans hmz
    obtain ⟨res, hres, hrel'⟩ := ih.1 P _ mid hc.seq_right.ifZero_then (by omega) hrel hmidz
    have hif := Exec.ifZero_true hc.seq_right (by omega) (by omega) (hval.trans hnt) hres
    exact ⟨res, by simpa [HeapStmt.compile, Stmt.len, Nat.add_assoc] using hg.seq hif, hrel'⟩
  | @loop_exit e b m he hzero =>
    let g := linearCode (e.compile 25)
    let w := Stmt.whileNz 2 25 (.seq b.compile g)
    have hr : LoopReady B (.loop e b) m m ((e.compile 25).length+1) := by
      intro P base actual hc hCap heq _ hr
      simp only [Stmt.len] at hCap
      have hCap' : base + 2 + (Stmt.seq b.compile (linearCode (e.compile 25))).len ≤ B := by
        simp only [Stmt.len]; omega
      have ex := Exec.whileNz_exit (B := B) hc (by omega) hCap' (hr.trans hzero)
      exact ⟨actual, by simpa using ex, heq⟩
    refine ⟨?_, hr⟩
    intro P base actual hc hCap heq hz
    change base + ((linearCode (e.compile 25)).len +
      (Stmt.whileNz 2 25 (.seq b.compile (linearCode (e.compile 25)))).len) ≤ B at hCap
    obtain ⟨mid, hg, hval, hrel⟩ := exec_guard hc.seq_left hB hz heq he
    obtain ⟨res, hex, hres⟩ := hr P (base+(linearCode (e.compile 25)).len) mid hc.seq_right (by omega) hrel
      ((hrel 2 (by decide)).trans ((heq 2 (by decide)).symm.trans hz)) hval
    have hh := hg.seq hex
    exact ⟨res, by simpa [HeapStmt.compile, Stmt.len] using hh, hres⟩
  | @loop_step e b m mid out t u he hnz hb ht ihb iht =>
    let g := linearCode (e.compile 25)
    let w := Stmt.whileNz 2 25 (.seq b.compile g)
    have hbound : TestAllowed B mid e := by cases ht <;> assumption
    have hu : (e.compile 25).length ≤ u := by cases ht <;> omega
    have hr : LoopReady B (.loop e b) m out ((e.compile 25).length+1+t+1+u) := by
      intro P base actual hc hCap heq hz hval
      simp only [Stmt.len] at hCap
      obtain ⟨afterBody, hBody, hRel⟩ := ihb.1 P (base+1) actual hc.whileNz_body.seq_left (by omega) heq hz
      have hmz : m 2 = 0 := (heq 2 (by decide)).symm.trans hz
      have hmidz : mid 2 = 0 := (hb.preservesRegisters 2 (by decide)).trans hmz
      have haZ : afterBody 2 = 0 := (hRel 2 (by decide)).trans hmidz
      obtain ⟨test, hTest, hTestVal, hTestRel⟩ := exec_guard hc.whileNz_body.seq_right hB haZ hRel hbound
      have htZ : test 2 = 0 := (hTestRel 2 (by decide)).trans hmidz
      have hCap' : base + 2 + (Stmt.seq b.compile (linearCode (e.compile 25))).len ≤ B := by
        simp only [Stmt.len]; omega
      obtain ⟨res, hres, hresRel⟩ := iht.2 P base test hc (by simp only [Stmt.len]; omega) hTestRel htZ hTestVal
      have ex := Exec.whileNz_step (B := B) hc (by omega) (by omega) hCap' (hval.trans_ne hnz)
        (hval.trans_le (e.eval_le he.1)) htZ (hBody.seq hTest) hres
      have heqSteps : 1 + (t + (e.compile 25).length) + 1 + (u - (e.compile 25).length) =
          (e.compile 25).length+1+t+1+u - (e.compile 25).length := by omega
      exact ⟨res, heqSteps ▸ ex, hresRel⟩
    refine ⟨?_, hr⟩
    intro P base actual hc hCap heq hz
    change base + ((linearCode (e.compile 25)).len +
      (Stmt.whileNz 2 25 (.seq b.compile (linearCode (e.compile 25)))).len) ≤ B at hCap
    obtain ⟨test, hg, hval, hrel⟩ := exec_guard hc.seq_left hB hz heq he
    obtain ⟨res, hex, hres⟩ := hr P (base+(linearCode (e.compile 25)).len) test hc.seq_right (by omega) hrel
      ((hrel 2 (by decide)).trans ((heq 2 (by decide)).symm.trans hz)) hval
    have ex := hg.seq hex
    have heqSteps : (e.compile 25).length + ((e.compile 25).length+1+t+1+u - (e.compile 25).length) =
        (e.compile 25).length+1+t+1+u := by omega
    exact ⟨res, heqSteps ▸ ex, hres⟩

private def HeapSpec (B : ℕ) (s : HeapStmt) (Pre Post : (ℕ → ℕ) → Prop) (cap : ℕ) : Prop :=
  ∀ m, Pre m → ∃ out t, t ≤ cap ∧ HeapExec B s m out t ∧ Post out

private theorem HeapSpec.seq {B t u : ℕ} {x y : HeapStmt} {Pre Mid Post : (ℕ → ℕ) → Prop}
    (hx : HeapSpec B x Pre Mid t) (hy : HeapSpec B y Mid Post u) :
    HeapSpec B (.seq x y) Pre Post (t+u) := by
  intro m hm
  obtain ⟨mid, i, hi, hex, hmid⟩ := hx m hm
  obtain ⟨out, j, hj, hey, hout⟩ := hy mid hmid
  exact ⟨out, i+j, Nat.add_le_add hi hj, .seq hex hey, hout⟩

private theorem HeapSpec.nop {B : ℕ} {Pre : (ℕ → ℕ) → Prop} :
    HeapSpec B .nop Pre Pre 0 := fun m hm => ⟨m, 0, le_refl _, .nop, hm⟩

private theorem HeapSpec.put {B : ℕ} {a v : AddrExpr} {Pre Post : (ℕ → ℕ) → Prop}
    (ha : ∀ m, Pre m → TestAllowed B m a ∧ v.bounds m B ∧ 26+v.depth ≤ 64 ∧ 64 ≤ a.eval m)
    (hp : ∀ m, Pre m → Post (Function.update m (a.eval m) (v.eval m))) :
    HeapSpec B (.put a v) Pre Post ((heapStore a v).len) := by
  intro m hm
  obtain ⟨haddr, hval, hdep, hlo⟩ := ha m hm
  exact ⟨_, _, le_rfl, .put haddr ⟨hval, hdep⟩ hlo, hp m hm⟩

private theorem HeapSpec.branch {B t u : ℕ} {e : AddrExpr} {x y : HeapStmt}
    {Pre Post : (ℕ → ℕ) → Prop} (ht : ∀ m, Pre m → TestAllowed B m e)
    (hx : HeapSpec B x (fun m => Pre m ∧ e.eval m ≠ 0) Post t)
    (hy : HeapSpec B y (fun m => Pre m ∧ e.eval m = 0) Post u) :
    HeapSpec B (.branch e x y) Pre Post ((e.compile 25).length + 2 + max t u) := by
  intro m hm
  by_cases he : e.eval m = 0
  · obtain ⟨out, steps, hsteps, he', hout⟩ := hy m ⟨hm, he⟩
    exact ⟨out, _, by omega, .branch_false (ht m hm) he he', hout⟩
  · obtain ⟨out, steps, hsteps, he', hout⟩ := hx m ⟨hm, he⟩
    exact ⟨out, _, by omega, .branch_true (ht m hm) he he', hout⟩

private theorem HeapSpec.loop {B cost : ℕ} {e : AddrExpr} {body : HeapStmt}
    (inv : (ℕ → ℕ) → Prop) (measure : (ℕ → ℕ) → ℕ)
    (ht : ∀ m, inv m → TestAllowed B m e)
    (hbody : ∀ k, HeapSpec B body (fun m => inv m ∧ e.eval m ≠ 0 ∧ measure m ≤ k)
      (fun m => inv m ∧ measure m < k) cost) (n : ℕ) :
    HeapSpec B (.loop e body) (fun m => inv m ∧ measure m ≤ n)
      (fun m => inv m ∧ e.eval m = 0)
      (n*((e.compile 25).length+cost+2)+(e.compile 25).length+1) := by
  induction n with
  | zero =>
    intro m hm
    by_cases h : e.eval m = 0
    · exact ⟨m, _, by simp, .loop_exit (ht m hm.1) h, hm.1, h⟩
    · obtain ⟨_, _, _, _, _, hh⟩ := hbody 0 m ⟨hm.1, h, hm.2⟩
      omega
  | succ n ih =>
    intro m hm
    by_cases h : e.eval m = 0
    · exact ⟨m, _, by omega, .loop_exit (ht m hm.1) h, hm.1, h⟩
    · obtain ⟨mid, t, hts, hrun, hmid, hk⟩ := hbody (n+1) m ⟨hm.1, h, hm.2⟩
      obtain ⟨out, u, hu, hrun', hout⟩ := ih mid ⟨hmid, by omega⟩
      exact ⟨out, _, by rw [Nat.succ_mul]; omega, .loop_step (ht m hm.1) h hrun hrun', hout⟩

private theorem HeapSpec.consequence {B c d : ℕ} {s : HeapStmt} {Pre Post Pre' Post' : (ℕ → ℕ) → Prop}
    (h : HeapSpec B s Pre Post c) (hp : ∀ m, Pre' m → Pre m) (hq : ∀ m, Post m → Post' m)
    (hc : c ≤ d) : HeapSpec B s Pre' Post' d := by
  intro m hm
  obtain ⟨out, t, ht, hrun, hout⟩ := h m (hp m hm)
  exact ⟨out, t, ht.trans hc, hrun, hq out hout⟩

private inductive Local where
  | capacity | exponent | activeBase | messageBase | rankBase | colorBase | maskBase | bagTable | remaining
  | leaf | parent | bag | pass | vertexCount | bagPtr | valuePtr | stateCount | row | vertex | color
  | rank | valid | key | shift | pos | added | changed | scan | neighborCount | testLeaf | productFuel
  | i | j | leftColor | matched | answer | tablePtr
  deriving DecidableEq

private def spillAddress (v : Local) : AddrExpr := .add (.reg 24) (.lit v.ctorIdx)
private def getLocal (v : Local) : AddrExpr := .read (spillAddress v)
private def setLocal (v : Local) (e : AddrExpr) : HeapStmt := .put (spillAddress v) e

private def heapSequence : List HeapStmt → HeapStmt
  | [] => .nop
  | s :: ss => .seq s (heapSequence ss)

local notation "⟦" v "⟧" => getLocal v
local infix:55 " .+. " => AddrExpr.add
local infix:55 " .-. " => AddrExpr.sub

private def atIndex (base offset : AddrExpr) : AddrExpr := .read (base .+. offset)
private def setIndex (base offset value : AddrExpr) : HeapStmt := .put (base .+. offset) value
private def incLocal (v : Local) : HeapStmt := setLocal v (⟦v⟧ .+. .lit 1)
private def decLocal (v : Local) : HeapStmt := setLocal v (⟦v⟧ .-. .lit 1)

private def loopRange (i : Local) (upper : AddrExpr) (body : HeapStmt) : HeapStmt :=
  .seq (setLocal i (.lit 0)) (.loop (upper .-. ⟦i⟧) (.seq body (incLocal i)))

private def evalProduct (dest : Local) (large small : AddrExpr) : HeapStmt :=
  heapSequence [setLocal .productFuel small, setLocal dest (.lit 0),
    .loop ⟦.productFuel⟧ (.seq (setLocal dest (⟦dest⟧ .+. large)) (decLocal .productFuel))]

private def radixPower (dest : Local) (count : AddrExpr) : HeapStmt :=
  heapSequence [setLocal dest (.lit 1), setLocal .exponent count,
    .loop ⟦.exponent⟧ (heapSequence [setLocal .added ⟦dest⟧, evalProduct dest ⟦.added⟧ (.reg 19),
      decLocal .exponent])]

private def allocateTables : HeapStmt := heapSequence [
  radixPower .capacity (.reg 23),
  setLocal .activeBase (.reg 24 .+. .lit 64),
  setLocal .bagTable (⟦.activeBase⟧ .+. .reg 20),
  evalProduct .added ⟦.capacity⟧ (.reg 20),
  setLocal .messageBase (⟦.bagTable⟧ .+. ⟦.added⟧),
  setLocal .rankBase (⟦.messageBase⟧ .+. ⟦.capacity⟧),
  setLocal .colorBase (⟦.rankBase⟧ .+. .reg 16),
  setLocal .maskBase (⟦.colorBase⟧ .+. .reg 16),
  loopRange .scan (.reg 20) (setIndex ⟦.activeBase⟧ ⟦.scan⟧ (.lit 1)),
  setLocal .remaining (.reg 20)]

private def prepareBag : HeapStmt := heapSequence [
  setLocal .bagPtr (atIndex (.reg 22) ⟦.bag⟧),
  setLocal .vertexCount (.read ⟦.bagPtr⟧), incLocal .bagPtr,
  radixPower .stateCount ⟦.vertexCount⟧,
  evalProduct .tablePtr ⟦.capacity⟧ ⟦.bag⟧,
  setLocal .tablePtr (⟦.tablePtr⟧ .+. ⟦.bagTable⟧),
  loopRange .scan ⟦.vertexCount⟧ (setIndex ⟦.rankBase⟧ ⟦.scan⟧ (.lit 0))]

private def bumpRanks : HeapStmt := heapSequence [
  setLocal .pos (.lit 0), setLocal .changed (.lit 1),
  HeapStmt.loop ⟦.changed⟧ <| HeapStmt.branch (⟦.vertexCount⟧ .-. ⟦.pos⟧)
    (heapSequence [
      setLocal .rank (atIndex ⟦.rankBase⟧ ⟦.pos⟧ .+. .lit 1),
      .branch (.reg 19 .-. ⟦.rank⟧)
        (.seq (setIndex ⟦.rankBase⟧ ⟦.pos⟧ ⟦.rank⟧) (setLocal .changed (.lit 0)))
        (.seq (setIndex ⟦.rankBase⟧ ⟦.pos⟧ (.lit 0)) (incLocal .pos))])
    (setLocal .changed (.lit 0))]

private def rankColors : HeapStmt := .seq (setLocal .valid (.lit 1)) <|
  loopRange .pos ⟦.vertexCount⟧ <| heapSequence [
    setLocal .vertex (atIndex ⟦.bagPtr⟧ ⟦.pos⟧),
    setLocal .valuePtr (atIndex (.reg 18) ⟦.vertex⟧),
    setLocal .rank (atIndex ⟦.rankBase⟧ ⟦.pos⟧),
    .branch (.read ⟦.valuePtr⟧ .-. ⟦.rank⟧)
      (setIndex ⟦.colorBase⟧ ⟦.pos⟧ (atIndex (⟦.valuePtr⟧ .+. .lit 1) ⟦.rank⟧))
      (setLocal .valid (.lit 0))]

private def edgesRespectColors : HeapStmt :=
  loopRange .i ⟦.vertexCount⟧ <| heapSequence [
    setLocal .leftColor (atIndex ⟦.colorBase⟧ ⟦.i⟧),
    evalProduct .shift (.reg 16) (atIndex ⟦.bagPtr⟧ ⟦.i⟧),
    setLocal .shift (⟦.shift⟧ .+. .reg 17),
    loopRange .j ⟦.vertexCount⟧ <| heapSequence [
      setLocal .vertex (atIndex ⟦.bagPtr⟧ ⟦.j⟧),
      .branch (atIndex ⟦.shift⟧ ⟦.vertex⟧)
        (heapSequence [setLocal .color (atIndex ⟦.colorBase⟧ ⟦.j⟧),
          .branch ((⟦.leftColor⟧ .-. ⟦.color⟧) .+. (⟦.color⟧ .-. ⟦.leftColor⟧))
            .nop (setLocal .valid (.lit 0))]) .nop]]

private def initializeBagTable : HeapStmt := .seq prepareBag <|
  loopRange .row ⟦.stateCount⟧ <| heapSequence [rankColors,
    .branch ⟦.valid⟧ edgesRespectColors .nop,
    setIndex ⟦.tablePtr⟧ ⟦.row⟧ ⟦.valid⟧, bumpRanks]

private def findRemovableLeaf : HeapStmt := heapSequence [
  setLocal .leaf (.reg 20),
  loopRange .testLeaf (.reg 20) <|
    .branch (atIndex ⟦.activeBase⟧ ⟦.testLeaf⟧) (heapSequence [
      setLocal .matched (.lit 0),
      setLocal .neighborCount (.lit 0),
      evalProduct .shift (.reg 20) ⟦.testLeaf⟧,
      setLocal .shift (.reg 21 .+. ⟦.shift⟧),
      loopRange .scan (.reg 20) <| .branch
        ((atIndex ⟦.activeBase⟧ ⟦.scan⟧ .+. atIndex ⟦.shift⟧ ⟦.scan⟧) .-. .lit 1)
        (.seq (incLocal .neighborCount) (setLocal .matched ⟦.scan⟧)) .nop,
      .branch ((⟦.neighborCount⟧ .-. .lit 1) .+. (.lit 1 .-. ⟦.neighborCount⟧)) .nop
        (.seq (setLocal .leaf ⟦.testLeaf⟧) (setLocal .parent ⟦.matched⟧))]) .nop]

private def bagMask (other : AddrExpr) : HeapStmt := heapSequence [
  loopRange .scan (.reg 16) (setIndex ⟦.maskBase⟧ ⟦.scan⟧ (.lit 0)),
  setLocal .valuePtr (atIndex (.reg 22) other),
  setLocal .vertex (.read ⟦.valuePtr⟧), incLocal .valuePtr,
  loopRange .pos ⟦.vertex⟧ (setIndex ⟦.maskBase⟧ (atIndex ⟦.valuePtr⟧ ⟦.pos⟧) (.lit 1))]

private def separatorKey : HeapStmt := heapSequence [
  setLocal .key (.lit 0), setLocal .pos ⟦.vertexCount⟧,
  HeapStmt.loop ⟦.pos⟧ <| heapSequence [decLocal .pos,
    setLocal .vertex (atIndex ⟦.bagPtr⟧ ⟦.pos⟧),
    .branch (atIndex ⟦.maskBase⟧ ⟦.vertex⟧) (heapSequence [
      setLocal .added ⟦.key⟧, evalProduct .key ⟦.added⟧ (.reg 19),
      setLocal .key (⟦.key⟧ .+. atIndex ⟦.rankBase⟧ ⟦.pos⟧)]) .nop]]

private def removeLeaf : HeapStmt := heapSequence [
  findRemovableLeaf,
  .branch (.reg 20 .-. ⟦.leaf⟧) (heapSequence [
    loopRange .scan ⟦.capacity⟧ (setIndex ⟦.messageBase⟧ ⟦.scan⟧ (.lit 0)),
    setLocal .bag ⟦.leaf⟧, prepareBag, bagMask ⟦.parent⟧,
    loopRange .row ⟦.stateCount⟧ (heapSequence [
      .branch (atIndex ⟦.tablePtr⟧ ⟦.row⟧)
        (.seq separatorKey (setIndex ⟦.messageBase⟧ ⟦.key⟧ (.lit 1))) .nop, bumpRanks]),
    setLocal .bag ⟦.parent⟧, prepareBag, bagMask ⟦.leaf⟧,
    loopRange .row ⟦.stateCount⟧ (heapSequence [
      .branch (atIndex ⟦.tablePtr⟧ ⟦.row⟧)
        (.seq separatorKey (setIndex ⟦.tablePtr⟧ ⟦.row⟧ (atIndex ⟦.messageBase⟧ ⟦.key⟧))) .nop, bumpRanks]),
    setIndex ⟦.activeBase⟧ ⟦.leaf⟧ (.lit 0), decLocal .remaining])
    (setLocal .remaining (.lit 0))]

private def dpHeap : HeapStmt := heapSequence [
  allocateTables, loopRange .bag (.reg 20) initializeBagTable,
  .loop (⟦.remaining⟧ .-. .lit 1) removeLeaf,
  setLocal .answer (.lit 0),
  loopRange .bag (.reg 20) <| .branch (atIndex ⟦.activeBase⟧ ⟦.bag⟧)
    (.seq prepareBag (loopRange .row ⟦.stateCount⟧ <|
      .branch (atIndex ⟦.tablePtr⟧ ⟦.row⟧) (setLocal .answer (.lit 1)) .nop)) .nop]

open RAMLib in
private def dpMachine : Stmt :=
  .seq decoder (.seq dpHeap.compile (.seq (linearCode ((getLocal .answer).compile 25))
    (linearCode [.const 1 1, .add 16 25 2])))

private def localVal (m : ℕ → ℕ) (v : Local) : ℕ := m (m 24 + v.ctorIdx)
private def updateLocal (m : ℕ → ℕ) (v : Local) (x : ℕ) : ℕ → ℕ :=
  Function.update m (m 24 + v.ctorIdx) x

@[simp] private theorem getLocal_eval (m : ℕ → ℕ) (v : Local) :
    (getLocal v).eval m = localVal m v := rfl

private theorem local_ctorIdx_lt (v : Local) : v.ctorIdx < 64 := by cases v <;> decide

private theorem local_ctorIdx_inj : Function.Injective Local.ctorIdx := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private theorem updateLocal_apply_of_ne {m : ℕ → ℕ} {v : Local} {x i : ℕ}
    (h : i ≠ m 24 + v.ctorIdx) : updateLocal m v x i = m i := Function.update_of_ne h ..

private theorem updateLocal_base {m : ℕ → ℕ} {v : Local} {x : ℕ} (h : 64 ≤ m 24) :
    updateLocal m v x 24 = m 24 := updateLocal_apply_of_ne (by omega)

private theorem localVal_update_self {m : ℕ → ℕ} {v : Local} {x : ℕ} (h : 64 ≤ m 24) :
    localVal (updateLocal m v x) v = x := by
  unfold localVal
  rw [updateLocal_base h]
  exact Function.update_self ..

private theorem localVal_update_ne {m : ℕ → ℕ} {v w : Local} {x : ℕ} (h : 64 ≤ m 24) (hne : w ≠ v) :
    localVal (updateLocal m v x) w = localVal m w := by
  unfold localVal
  rw [updateLocal_base h]
  apply updateLocal_apply_of_ne
  simpa using local_ctorIdx_inj.ne hne

private def SpillRoom (B : ℕ) (m : ℕ → ℕ) : Prop := 64 ≤ m 24 ∧ m 24 + 64 ≤ B

private theorem spillAddress_allowed {B : ℕ} {m : ℕ → ℕ} (h : SpillRoom B m) (v : Local) :
    TestAllowed B m (spillAddress v) ∧ 64 ≤ (spillAddress v).eval m := by
  have hl := h.1
  have hh := h.2
  have hv := local_ctorIdx_lt v
  change (((24 < 25 ∧ m 24 ≤ B) ∧ v.ctorIdx ≤ B ∧ m 24 + v.ctorIdx ≤ B) ∧ (25+2 ≤ 64)) ∧
    64 ≤ m 24 + v.ctorIdx
  omega

private theorem getLocal_bounds {B : ℕ} {m : ℕ → ℕ} (h : SpillRoom B m) {v : Local}
    (hv : localVal m v ≤ B) : (getLocal v).bounds m B :=
  ⟨(spillAddress_allowed h v).1.1, (spillAddress_allowed h v).2, hv⟩

private theorem HeapSpec.setLocal {B : ℕ} {v : Local} {e : AddrExpr} {Pre Post : (ℕ → ℕ) → Prop}
    (hroom : ∀ m, Pre m → SpillRoom B m) (he : ∀ m, Pre m → e.bounds m B) (hd : 26+e.depth ≤ 64)
    (hp : ∀ m, Pre m → Post (updateLocal m v (e.eval m))) :
    HeapSpec B (setLocal v e) Pre Post ((heapStore (spillAddress v) e).len) := by
  apply HeapSpec.put (fun m hm => ?_) hp
  have h := spillAddress_allowed (hroom m hm) v
  exact ⟨h.1, he m hm, hd, h.2⟩

private theorem incLocal_exec {B : ℕ} {m : ℕ → ℕ} {v : Local}
    (hr : SpillRoom B m) (h : localVal m v + 1 ≤ B) :
    HeapExec B (incLocal v) m (updateLocal m v (localVal m v+1)) 10 := by
  have hs := spillAddress_allowed hr v
  have he : (getLocal v .+. .lit 1).bounds m B :=
    ⟨getLocal_bounds (v := v) hr (by omega), (show (1 : ℕ) ≤ B by omega), h⟩
  exact .put hs.1 ⟨he, by change 26 + 2 ≤ 64; decide⟩ hs.2

private theorem decLocal_exec {B : ℕ} {m : ℕ → ℕ} {v : Local}
    (hr : SpillRoom B m) (h : localVal m v ≤ B) (hB : 1 ≤ B) :
    HeapExec B (decLocal v) m (updateLocal m v (localVal m v-1)) 10 := by
  have hs := spillAddress_allowed hr v
  have he : (getLocal v .-. .lit 1).bounds m B := ⟨getLocal_bounds hr h, hB⟩
  exact .put hs.1 ⟨he, by change 26 + 2 ≤ 64; decide⟩ hs.2

private theorem exec_loopRange {B N cost : ℕ} (i : Local) (upper : AddrExpr) (body : HeapStmt)
    (Inv : ℕ → (ℕ → ℕ) → Prop) (hN : N ≤ B) (hd : 25+max upper.depth 3 ≤ 64)
    (hroom : ∀ j m, Inv j m → SpillRoom B m)
    (hupper : ∀ j m, Inv j m → upper.bounds m B ∧ upper.eval m = N)
    (h0 : ∀ m, Inv 0 m → Inv 0 (updateLocal m i 0))
    (hStep : ∀ j < N, ∀ m, Inv j m → localVal m i = j →
      ∃ out t, t ≤ cost ∧ HeapExec B body m out t ∧ Inv (j+1) out ∧ localVal out i = j)
    (hInv : ∀ j < N, ∀ m, Inv (j+1) m → localVal m i = j → Inv (j+1) (updateLocal m i (j+1))) :
    HeapSpec B (loopRange i upper body) (Inv 0) (fun m => Inv N m ∧ localVal m i = N)
      (N * (((upper .-. getLocal i).compile 25).length+cost+10+2) +
        ((upper .-. getLocal i).compile 25).length+5+1) := by
  let cond := upper .-. getLocal i
  let pre (m : ℕ → ℕ) : Prop := localVal m i ≤ N ∧ Inv (localVal m i) m
  have safe (m : ℕ → ℕ) (hm : pre m) : TestAllowed B m cond := by
    refine ⟨⟨(hupper _ _ hm.2).1, getLocal_bounds (hroom _ _ hm.2) (hm.1.trans hN)⟩, hd⟩
  have hcond (m : ℕ → ℕ) (hm : pre m) : cond.eval m = N - localVal m i := by
    dsimp [cond, AddrExpr.eval]
    rw [(hupper _ _ hm.2).2]
  have bodySpec (k : ℕ) : HeapSpec B (.seq body (incLocal i))
      (fun m => pre m ∧ cond.eval m ≠ 0 ∧ N-localVal m i ≤ k)
      (fun m => pre m ∧ N-localVal m i < k) (cost+10) := by
    rintro m ⟨hm, hGuard, hk⟩
    have hi : localVal m i < N := by rw [hcond m hm] at hGuard; omega
    obtain ⟨out, t, ht, hex, hI, hIVal⟩ := hStep _ hi _ hm.2 rfl
    have hr := hroom _ _ hI
    let tail : ℕ → ℕ := updateLocal out i (localVal out i+1)
    have htail : localVal tail i = localVal m i+1 := by
      rw [localVal_update_self hr.1, hIVal]
    have hhex := incLocal_exec hr (show localVal out i + 1 ≤ B by omega)
    have hn : Inv (localVal tail i) tail := by
      rw [htail]
      simpa [tail, hIVal] using hInv _ hi _ hI hIVal
    exact ⟨tail, t+10, by omega, .seq hex hhex, ⟨by omega, hn⟩, by omega⟩
  have hl := HeapSpec.loop pre (fun m => N - localVal m i) safe bodySpec N
  intro m hm
  have hR := hroom 0 m hm
  let initial := updateLocal m i 0
  have hs := spillAddress_allowed hR i
  have hi : HeapExec B (setLocal i (.lit 0)) m initial 5 :=
    HeapExec.put (a := spillAddress i) (v := AddrExpr.lit 0) hs.1 ⟨Nat.zero_le _, by decide⟩ hs.2
  have hval : localVal initial i = 0 := localVal_update_self hR.1
  have hpre : pre initial := by rw [show pre initial = (_ ∧ _) from rfl, hval]; exact ⟨Nat.zero_le _, h0 m hm⟩
  obtain ⟨out, time, ht, he, hp, hg⟩ := hl initial ⟨hpre, by omega⟩
  have hout : localVal out i = N := by have := hp.1; rw [hcond out hp] at hg; omega
  have invOut := hp.2
  rw [hout] at invOut
  refine ⟨out, 5+time, ?_, .seq hi he, invOut, hout⟩
  have hE : (cond.compile 25).length+ (cost+10) + 2 = (cond.compile 25).length+cost+10+2 := by omega
  rw [hE] at ht
  change 5 + time ≤ N * ((cond.compile 25).length+cost+10+2) + (cond.compile 25).length+5+1
  omega

private theorem setLocal_exec {B : ℕ} {m : ℕ → ℕ} {v : Local} {e : AddrExpr}
    (hr : SpillRoom B m) (h : e.bounds m B) (hd : 26+e.depth ≤ 64) :
    HeapExec B (setLocal v e) m (updateLocal m v (e.eval m)) ((heapStore (spillAddress v) e).len) := by
  have hs := spillAddress_allowed hr v
  exact .put hs.1 ⟨h, hd⟩ hs.2

private theorem SpillRoom.update {B : ℕ} {m : ℕ → ℕ} (h : SpillRoom B m) (v : Local) (x : ℕ) :
    SpillRoom B (updateLocal m v x) := by unfold SpillRoom; rw [updateLocal_base h.1]; exact h

private def writeProduct (m : ℕ → ℕ) (dest : Local) (x : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  updateLocal (updateLocal m .productFuel fuel) dest x

private theorem writeProduct_fuel {m : ℕ → ℕ} {dest : Local} {x fuel : ℕ}
    (hr : 64 ≤ m 24) (hne : dest ≠ .productFuel) : localVal (writeProduct m dest x fuel) .productFuel = fuel := by
  unfold writeProduct
  rw [localVal_update_ne (by rwa [updateLocal_base hr]) (Ne.symm hne), localVal_update_self hr]

private theorem writeProduct_dest {m : ℕ → ℕ} {dest : Local} {x fuel : ℕ} (hr : 64 ≤ m 24) :
    localVal (writeProduct m dest x fuel) dest = x := by
  unfold writeProduct
  apply localVal_update_self
  rwa [updateLocal_base hr]

private theorem writeProduct_comm {m : ℕ → ℕ} {dest : Local} {val fuel val' fuel' : ℕ}
    (hr : 64 ≤ m 24) (hne : dest ≠ .productFuel) :
    updateLocal (updateLocal (writeProduct m dest val fuel) dest val') .productFuel fuel' =
      writeProduct m dest val' fuel' := by
  have hne' : m 24 + dest.ctorIdx ≠ m 24 + Local.productFuel.ctorIdx := by
    simpa using local_ctorIdx_inj.ne hne
  have h1 : updateLocal m .productFuel fuel 24 = m 24 := updateLocal_base hr
  have h2 : writeProduct m dest val fuel 24 = m 24 := by
    unfold writeProduct
    rw [updateLocal_base (by rwa [h1]), h1]
  have h3 : updateLocal (writeProduct m dest val fuel) dest val' 24 = m 24 := by
    rw [updateLocal_base (by rwa [h2]), h2]
  have h4 : updateLocal m .productFuel fuel' 24 = m 24 := updateLocal_base hr
  change Function.update (updateLocal (writeProduct m dest val fuel) dest val')
    (updateLocal (writeProduct m dest val fuel) dest val' 24 + Local.productFuel.ctorIdx) fuel' = _
  rw [h3]
  change Function.update (Function.update (writeProduct m dest val fuel)
    (writeProduct m dest val fuel 24 + dest.ctorIdx) val') (m 24 + Local.productFuel.ctorIdx) fuel' = _
  rw [h2]
  unfold writeProduct updateLocal at h1 h4 ⊢
  rw [h1, h4]
  funext i
  by_cases hi : i = m 24 + dest.ctorIdx
  · subst i
    simp only [Function.update_self, Function.update_of_ne hne']
  by_cases hj : i = m 24 + Local.productFuel.ctorIdx
  · subst i
    simp only [Function.update_self, Function.update_of_ne hne'.symm]
  simp only [Function.update_of_ne hi, Function.update_of_ne hj]

private theorem AddrExpr.compile_sameLength (e : AddrExpr) (p q : ℕ) :
    (e.compile p).length = (e.compile q).length := by
  induction e generalizing p q with
  | lit => rfl
  | reg => rfl
  | read a ih => simp [compile, ih p q]
  | add x y ihx ihy | sub x y ihx ihy => simp [compile, ihx p q, ihy (p+1) (q+1)]

set_option maxHeartbeats 800000 in
private theorem exec_evalProduct {B : ℕ} {m : ℕ → ℕ} (dest : Local) (large small : AddrExpr)
    (hroom : SpillRoom B m) (hne : dest ≠ .productFuel)
    (hs : small.bounds m B) (hsd : 26+small.depth ≤ 64) (hld : 26+max 2 (1+large.depth) ≤ 64)
    (hUseful : ∀ x i, large.bounds (writeProduct m dest x i) B ∧ large.eval (writeProduct m dest x i) = large.eval m)
    (hProd : large.eval m * small.eval m ≤ B) :
    ∃ t, t ≤ ((small.compile 26).length+4)+5+
        (small.eval m)*((large.compile 27).length+25)+8 ∧
      HeapExec B (evalProduct dest large small) m (writeProduct m dest (large.eval m * small.eval m) 0) t := by
  let b := small.eval m
  let a := large.eval m
  have hb := small.eval_le hs
  have hr (x i : ℕ) : SpillRoom B (writeProduct m dest x i) := (hroom.update ..).update ..
  have ht := setLocal_exec (v := .productFuel) hroom hs hsd
  let m₁ := updateLocal m .productFuel b
  have hk := setLocal_exec (v := dest) (e := .lit 0) (hroom.update .productFuel b) (Nat.zero_le _) (by decide)
  let write (i : ℕ) := writeProduct m dest (a * (b-i)) i
  let step := HeapStmt.seq (setLocal dest (getLocal dest .+. large)) (decLocal .productFuel)
  have loop (i : ℕ) (hi : i ≤ b) : ∃ t, t ≤ i*((large.compile 27).length+25)+5 ∧
      HeapExec B (.loop (getLocal .productFuel) step) (write i) (write 0) t := by
    induction i with
    | zero =>
      have h0 : (getLocal .productFuel).eval (write 0) = 0 := writeProduct_fuel hroom.1 hne
      have hBounds : TestAllowed B (write 0) (getLocal .productFuel) :=
        ⟨getLocal_bounds (hr ..) (by change (getLocal .productFuel).eval (write 0) ≤ B; rw [h0]; omega), by decide⟩
      exact ⟨5, by simp, .loop_exit hBounds h0⟩
    | succ i ih =>
      have hf : localVal (write (i+1)) .productFuel = i+1 := writeProduct_fuel hroom.1 hne
      have hv : localVal (write (i+1)) dest = a*(b-(i+1)) := writeProduct_dest hroom.1
      have hUseful' := hUseful (a*(b-(i+1))) (i+1)
      have he : (getLocal dest .+. large).eval (write (i+1)) = a*(b-i) := by
        change localVal (write (i+1)) dest + large.eval (write (i+1)) = _
        rw [hv, hUseful'.2, show b-i = b-(i+1)+1 by omega, Nat.mul_add, Nat.mul_one]
      have hLe : a*(b-i) ≤ B := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hProd
      have hOpt : (getLocal dest .+. large).bounds (write (i+1)) B := by
        refine ⟨getLocal_bounds (hr ..) ?_, hUseful'.1, ?_⟩
        · rw [hv]
          exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hProd
        · change (getLocal dest .+. large).eval (write (i+1)) ≤ B
          rw [he]; exact hLe
      let mid := updateLocal (write (i+1)) dest (a*(b-i))
      have hS := setLocal_exec (v := dest) (hr (a*(b-(i+1))) (i+1)) hOpt hld
      rw [he] at hS
      have hf' : localVal mid .productFuel = i+1 :=
        (localVal_update_ne (hr ..).1 (Ne.symm hne)).trans hf
      have hS' := decLocal_exec ((hr (a*(b-(i+1))) (i+1)).update dest (a*(b-i)))
        (show localVal mid .productFuel ≤ B by omega) (by omega)
      have heMid : updateLocal mid .productFuel (localVal mid .productFuel - 1) = write i := by
        rw [hf', Nat.add_sub_cancel]
        exact writeProduct_comm hroom.1 hne
      rw [heMid] at hS'
      obtain ⟨rest, hrest, hr'⟩ := ih (by omega)
      have hBounds : TestAllowed B (write (i+1)) (getLocal .productFuel) :=
        ⟨getLocal_bounds (hr ..) (by rw [hf]; omega), by decide⟩
      have hStep := HeapExec.loop_step hBounds (show (getLocal .productFuel).eval (write (i+1)) ≠ 0 by
        rw [getLocal_eval, hf]; omega) (.seq hS hS') hr'
      refine ⟨_, ?_, hStep⟩
      change 4 + 1 + ((heapStore (spillAddress dest) (getLocal dest .+. large)).len + 10) + 1 + rest ≤ _
      simp only [heapStore, linearCode_len, List.length_append, AddrExpr.compile, getLocal, spillAddress,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.succ_mul]
      omega
  obtain ⟨t, hcost, hex⟩ := loop b le_rfl
  have hInit : write b = updateLocal m₁ dest 0 := by simp [write, writeProduct, m₁]
  have hOut : write 0 = writeProduct m dest (a*b) 0 := by simp [write]
  rw [hInit, hOut] at hex
  have hall := ht.seq (hk.seq (hex.seq HeapExec.nop))
  refine ⟨_, ?_, hall⟩
  change _ ≤ ((small.compile 26).length+4)+5 + b*((large.compile 27).length+25)+8
  simp only [heapStore, linearCode_len, List.length_append, AddrExpr.compile, spillAddress,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  omega
private theorem rowPointers_get {src : ℕ} (rows : List (List ℕ)) {i : ℕ} (hi : i < rows.length) :
    (rowPointers src rows).getD i 0 = src + (rowCode (rows.take i)).length := by
  induction rows generalizing src i with
  | nil => simp at hi
  | cons row rows ih =>
    cases i with
    | zero => simp [rowPointers, rowCode]
    | succ i =>
      simp only [rowPointers, List.getD_cons_succ, List.take_succ_cons, rowCode_cons, List.length_append,
        List.length_cons]
      rw [ih (src := src+row.length+1) (i := i) (by simp at hi; omega)]
      omega

private theorem rowCode_append (xs ys : List (List ℕ)) : rowCode (xs++ys) = rowCode xs ++ rowCode ys := by
  simp [rowCode]

private theorem readSlice_append_left {m : ℕ → ℕ} {ptr : ℕ} {xs ys : List ℕ}
    (h : readSlice m ptr (xs++ys)) : readSlice m ptr xs := by
  intro i hi
  rw [h i (by simp; omega), List.getD_append _ _ _ _ hi]

private theorem readSlice_append_right {m : ℕ → ℕ} {ptr : ℕ} {xs ys : List ℕ}
    (h : readSlice m ptr (xs++ys)) : readSlice m (ptr+xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc, h _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

private theorem row_at {m : ℕ → ℕ} {src : ℕ} {rows : List (List ℕ)}
    (h : readSlice m src (rowCode rows)) (i : Fin rows.length) :
    let ptr := (rowPointers src rows).getD i.val 0
    m ptr = rows[i.val].length ∧ readSlice m (ptr+1) rows[i.val] := by
  rw [rowPointers_get rows i.isLt]
  have hrows : rows = rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) :=
    by
      have hh := (List.take_append_getElem i.isLt ▸ List.take_append_drop (i.val+1) rows).symm
      simpa only [List.append_assoc, List.singleton_append] using hh
  have hcode := congrArg rowCode hrows
  have hh : readSlice m src (rowCode (rows.take i.val) ++ ((rows[i.val].length :: rows[i.val]) ++
      rowCode (rows.drop (i.val+1)))) := by
    rw [← rowCode_cons, ← rowCode_append, ← hrows]
    exact h
  have hr := readSlice_append_left (readSlice_append_right hh)
  have hel := hr 0 (by simp)
  refine ⟨by simpa using hel, ?_⟩
  intro j hj
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using hr (j+1) (by simp; omega)

private theorem matrixRow {n : ℕ} (G : GraphInput n) (i : Fin n) :
    graphMatrix G =
      ((List.finRange n).take i.val).flatMap (adjRow G) ++ adjRow G i ++
        ((List.finRange n).drop (i.val+1)).flatMap (adjRow G) := by
  let ls := List.finRange n
  have hi : i.val < ls.length := by simp [ls]
  have he : ls = ls.take i.val ++ [i] ++ ls.drop (i.val+1) := by
    have ht := (List.take_append_getElem hi ▸ List.take_append_drop (i.val+1) ls).symm
    simpa [ls] using ht
  change ls.flatMap (adjRow G) = _
  conv_lhs => rw [he]
  simp [List.flatMap_append, ls]

private theorem rowLength_graphMatrix {n : ℕ} (G : GraphInput n) (ls : List (Fin n)) :
    (ls.flatMap (adjRow G)).length = ls.length * n := by
  induction ls with
  | nil => simp
  | cons i ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
    simp [adjRow, Nat.add_comm]

private theorem matrix_at {m : ℕ → ℕ} {n src : ℕ} (G : GraphInput n)
    (h : readSlice m src (graphMatrix G)) (u v : Fin n) :
    m (src+u.val*n+v.val) = if G.graph.Adj u v then 1 else 0 := by
  rw [matrixRow G u, List.append_assoc] at h
  have hr := readSlice_append_left (readSlice_append_right h)
  have hp : (((List.finRange n).take u.val).flatMap (adjRow G)).length = u.val*n := by
    rw [rowLength_graphMatrix]; simp
  rw [hp] at hr
  rw [hr v.val (by simp [adjRow])]
  simp [adjRow]
private theorem graphSize_le_input {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) :
    n + D.count ≤ (instanceWords G L D).length := by
  rw [instanceWords_chunks]
  simp only [List.length_append, graphCode_length]
  have hn := Nat.le_mul_self n
  have hb := Nat.le_mul_self D.count
  omega

private def dpSteps {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) : ℕ :=
  (inputCost (instanceWords G L D) + 1)^8 * (rowMax 1 (inputRows L))^(maxBag D.bag)

private theorem exec_dpMachine_of_heap {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n)
    (C : ℕ) (hC : ∀ m, DecodedLayout G L D m →
      ∃ out t, t ≤ C * dpSteps G L D ∧
        HeapExec (dpSpaceLimit (instanceWords G L D) (dpMachine.len+64)) dpHeap m out t ∧
          localVal out .answer ≤ 1 ∧ (localVal out .answer = 1 ↔ listColorable G L)) :
    ∃ (m : ℕ → ℕ) (steps : ℕ),
      RAMLib.Exec (dpMachine.compile 0 ++ [MinrankTW.Instr.halt]) 0 dpMachine.len
        (dpSpaceLimit (instanceWords G L D) (dpMachine.len+64))
        (initialMemory (instanceWords G L D)) m steps ∧
      steps ≤ (C+60)*dpSteps G L D ∧ m 1 = 1 ∧
        ((m 16 = 1 ∧ listColorable G L) ∨ (m 16 = 0 ∧ ¬listColorable G L)) := by
  let x := instanceWords G L D
  let B := dpSpaceLimit x (dpMachine.len+64)
  let P := dpMachine.compile 0 ++ [MinrankTW.Instr.halt]
  let answerCode := linearCode ((getLocal .answer).compile 25)
  let writeCode := linearCode [.const 1 1, .add 16 25 2]
  let finish := RAMLib.Stmt.seq answerCode writeCode
  have h := RAMLib.contains_compile_self dpMachine
  change RAMLib.Contains P 0 (.seq decoder (.seq dpHeap.compile finish)) at h
  have hb := dpSpaceLimit_base x (dpMachine.len+64)
  have hB : 64 ≤ B := by have := le_trans (le_max_left _ _) hb; change _ ≤ B at this; omega
  have hCap : dpMachine.len ≤ B := by have := le_trans (le_max_left _ _) hb; change _ ≤ B at this; omega
  change decoder.len + (dpHeap.compile.len + finish.len) ≤ B at hCap
  have hLen := graphSize_le_input G L D
  have hLim : 66 + x.length + n + D.count ≤ B := by
    have hl : 64 + 4*x.length + (dpMachine.len+64) ≤ B := (le_max_left _ _).trans hb
    change n + D.count ≤ x.length at hLen
    omega
  have hword : ∀ i < x.length, x.getD i 0 ≤ B :=
    fun i hi => (inputWord_le hi).trans ((le_max_right _ _).trans hb)
  obtain ⟨mid, u, he, hsteps, hDec⟩ := exec_decoder G L D h.seq_left (by omega) hLim hword
  obtain ⟨out, t, ht, run, hbit, hP⟩ := hC mid hDec
  change HeapExec B dpHeap mid out t at run
  change u ≤ 7*x.length + 14*n + 14*D.count + 36 at hsteps
  obtain ⟨actual, run', eq⟩ := (exec_heap run hB).1 P decoder.len mid h.seq_right.seq_left
    (by omega) (ObservableEq.refl _) hDec.zero
  have hHeap : out 24 = mid 24 := run.preservesRegisters _ (by decide)
  have hZero : out 2 = 0 := (run.preservesRegisters _ (by decide)).trans hDec.zero
  have hge : 64 ≤ mid 24 := by rw [hDec.heap, hDec.bagsBase, hDec.allowedBase]; omega
  have hp : mid 24 + 64 ≤ B := by
    have hl : 64 + 4*x.length + (dpMachine.len+64) ≤ B := (le_max_left _ _).trans hb
    rw [hDec.heap, hDec.bagsBase, hDec.allowedBase]
    change n + D.count ≤ x.length at hLen
    change 64 + x.length + n + D.count + 64 ≤ B
    omega
  have room : SpillRoom B out := by unfold SpillRoom; rw [hHeap]; exact ⟨hge, hp⟩
  have ready : TestAllowed B out (getLocal .answer) :=
    ⟨getLocal_bounds room (by omega), by decide⟩
  have hF : RAMLib.Contains P (decoder.len + dpHeap.compile.len) finish := h.seq_right.seq_right
  have hz : actual 2 = 0 := (eq 2 (by decide)).trans hZero
  obtain ⟨tmp, he', ha, hRel⟩ := exec_guard hF.seq_left hB hz eq ready
  have hz' : tmp 2 = 0 := (hRel 2 (by decide)).trans hZero
  have safe : linearSafe B tmp [.const 1 1, .add 16 25 2] := by
    have h25 : tmp 25 ≤ B := ha.trans_le (hbit.trans (by omega))
    simp [linearSafe, Basic.safe, Basic.effect, hz', h25]; omega
  let fin := [.const 1 1, .add 16 25 2].foldl Basic.effect tmp
  have hef := exec_linear [.const 1 1, .add 16 25 2] hF.seq_right safe
  have run' := he.seq (run'.seq (he'.seq hef))
  have h16 : fin 16 = localVal out .answer := by simp [fin, Basic.effect, ha, hz']
  have h1 : fin 1 = 1 := by simp [fin, Basic.effect]
  refine ⟨fin, _, run', ?_, h1, ?_⟩
  · have hlo : 1 ≤ rowMax 1 (inputRows L) := rowMax_initial_le ..
    have hdp : x.length + 1 ≤ dpSteps G L D := by
      have hcost : x.length + 1 ≤ inputCost x + 1 := Nat.succ_le_succ (inputLength_le x)
      have hPow : inputCost x + 1 ≤ (inputCost x + 1)^8 := by
        simpa using (Nat.pow_le_pow_right (show 0 < inputCost x + 1 by omega) (show 1 ≤ 8 by decide))
      exact (hcost.trans hPow).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < rowMax 1 (inputRows L)) _))
    have hu : u + 6 ≤ 60 * dpSteps G L D := by change n+D.count ≤ x.length at hLen; omega
    change u + (t + 6) ≤ (C+60)*dpSteps G L D
    rw [Nat.add_mul]
    omega
  · by_cases hyes : localVal out .answer = 1
    · exact Or.inl ⟨h16.trans hyes, hP.mp hyes⟩
    · exact Or.inr ⟨h16.trans (by omega), fun hp => hyes (hP.mpr hp)⟩

open MinrankTW RAMLib in
private theorem reduction_to_heap
    (h : ∃ C : ℕ, ∀ (n k : ℕ) (G : GraphInput n) (L : Fin n → Finset (Fin k))
      (D : TreeData n), D.valid G → ∀ m, DecodedLayout G L D m →
      ∃ out t, t ≤ C * dpSteps G L D ∧
        HeapExec (dpSpaceLimit (instanceWords G L D) (dpMachine.len+64)) dpHeap m out t ∧
          localVal out .answer ≤ 1 ∧ (localVal out .answer = 1 ↔ listColorable G L)) :
    ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧ deterministic A ∧
      ∀ (n k : ℕ) (G : GraphInput n) (L : Fin n → Finset (Fin k))
        (D : TreeData n), D.valid G →
        let x := graphCode G ++ listCode L ++ D.code
        runWithin A x (polynomial C d x * widthFactor k D.width)
          (answers (listColorable G L)) := by
  obtain ⟨C, hC⟩ := h
  apply assembleRAM dpMachine ((C : ℝ) + 60) (dpMachine.len + 64 + 147) 9 2 (by positivity) (by positivity)
  intro n k G L D hD x
  obtain ⟨m, t, he, hsteps, ho⟩ := exec_dpMachine_of_heap G L D C (hC n k G L D hD)
  let B := dpSpaceLimit x (dpMachine.len+64)
  refine ⟨m, t, B, he, ?_, ?_, ho⟩
  swap
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using dpSpaceLimit_log x (dpMachine.len+64)
  have hLocal : (rowMax 1 (inputRows L))^(maxBag D.bag) ≤ (inputCost x + 1) *
      (max 1 k)^(maxBag D.bag - 1) := by
    have ha : rowMax 1 (inputRows L) ≤ max 1 k := by
      apply rowMax_le (le_max_left ..)
      intro r hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      simp only [List.length_map, Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simp)
    have hin : rowMax 1 (inputRows L) ≤ inputCost x + 1 := by
      apply rowMax_le (by omega)
      intro r hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      simp only [List.length_map, Finset.length_sort]
      have hx : (listCode L).length ≤ x.length := by dsimp [x]; simp; omega
      exact (list_card_le_codeLength L v).trans (hx.trans ((inputLength_le _).trans (Nat.le_succ _)))
    cases hm : maxBag D.bag with
    | zero => simp
    | succ p =>
      simp only [pow_succ', Nat.succ_sub_one]
      exact Nat.mul_le_mul hin (Nat.pow_le_pow_left ha _)
  have hNat : t ≤ (C + 60) * (inputCost x+1)^9 * (max 1 k)^(maxBag D.bag-1) := by
    refine hsteps.trans ?_
    unfold dpSteps
    change (C+60) * ((inputCost x+1)^8 * _) ≤ _
    calc
      _ ≤ (C+60) * ((inputCost x+1)^8 * ((inputCost x+1) * (max 1 k)^(maxBag D.bag-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLocal)
      _ = _ := by rw [show (9 : ℕ) = 8+1 from rfl, pow_succ]; ring
  change (t : ℝ) ≤ polynomial ((C : ℝ)+60) 9 x * widthFactor k ((maxBag D.bag : ℤ)-1)
  rw [widthFactor_nat]
  unfold polynomial
  exact_mod_cast hNat
/-- The cells outside a set of written addresses retain their initial values. -/
private def Frame (m out : ℕ → ℕ) (writes : ℕ → Prop) : Prop :=
  ∀ i, ¬writes i → out i = m i

private theorem Frame.refl (m : ℕ → ℕ) (writes : ℕ → Prop) : Frame m m writes := fun _ _ => rfl
private theorem Frame.trans {m n p : ℕ → ℕ} {writes : ℕ → Prop}
    (h : Frame m n writes) (h' : Frame n p writes) : Frame m p writes :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem Frame.mono {m n : ℕ → ℕ} {s t : ℕ → Prop}
    (h : Frame m n s) (hl : ∀ i, s i → t i) : Frame m n t :=
  fun i hi => h i fun hs => hi (hl i hs)

private def localsWritten (base : ℕ) (vs : List Local) (i : ℕ) : Prop :=
  ∃ v ∈ vs, i = base + v.ctorIdx

private theorem Frame.keepsLocal {m out : ℕ → ℕ} {vs : List Local}
    (hf : Frame m out (localsWritten (m 24) vs)) (hr : 64 ≤ m 24) {v : Local} (hv : v ∉ vs) :
    localVal out v = localVal m v := by
  have hp := hf 24 (by rintro ⟨w, _, h⟩; omega)
  change out (out 24 + v.ctorIdx) = m (m 24 + v.ctorIdx)
  rw [hp]
  apply hf
  rintro ⟨w, hw, h⟩
  exact hv (local_ctorIdx_inj (Nat.add_left_cancel h) ▸ hw)

private theorem Frame.spillRoom {m out : ℕ → ℕ} {B : ℕ} {vs : List Local}
    (hf : Frame m out (localsWritten (m 24) vs)) (hr : SpillRoom B m) : SpillRoom B out := by
  have h := hr.1
  unfold SpillRoom
  rw [hf 24 (by rintro ⟨w, _, h⟩; omega)]
  exact hr

private theorem updateLocal_frame (m : ℕ → ℕ) (v : Local) (x : ℕ) :
    Frame m (updateLocal m v x) (localsWritten (m 24) [v]) :=
  fun i hi => updateLocal_apply_of_ne fun he => hi ⟨v, by simp, he⟩

private theorem writeProduct_frame {m : ℕ → ℕ} (hr : 64 ≤ m 24) (dest : Local) (x i : ℕ) :
    Frame m (writeProduct m dest x i) (localsWritten (m 24) [.productFuel, dest]) := by
  unfold writeProduct
  refine Frame.trans ((updateLocal_frame m .productFuel i).mono ?_) ?_
  · simp [localsWritten]
  have h := updateLocal_frame (updateLocal m .productFuel i) dest x
  rw [updateLocal_base hr] at h
  exact h.mono (by simp [localsWritten])

private def powerWrites (dest : Local) : List Local := [dest, .exponent, .added, .productFuel]

set_option maxHeartbeats 1300000 in
private theorem exec_radixPower {B : ℕ} {m : ℕ → ℕ} (dest : Local) (count : AddrExpr) (a N : ℕ)
    (hr : SpillRoom B m) (ha : 0 < a) (hb : a ≤ B) (hradix : m 19 = a) (hN : N ≤ B)
    (hp : a^N ≤ B) (hd : dest ∉ [Local.exponent, .added, .productFuel])
    (hcDepth : 26+count.depth ≤ 64)
    (hc : ∀ out, Frame m out (localsWritten (m 24) (powerWrites dest)) → count.bounds out B ∧ count.eval out = N) :
    ∃ out t, t ≤ N*(29*a+60)+(count.compile 26).length+16 ∧
      HeapExec B (radixPower dest count) m out t ∧ localVal out dest = a^N ∧
      Frame m out (localsWritten (m 24) (powerWrites dest)) := by
  let W := localsWritten (m 24) (powerWrites dest)
  have preserveBase {out} (h : Frame m out W) : out 24 = m 24 :=
    h 24 (by have := hr.1; rintro ⟨v, _, he⟩; omega)
  have preserveRadix {out} (h : Frame m out W) : out 19 = a :=
    (h 19 (by have := hr.1; rintro ⟨v, _, he⟩; omega)).trans hradix
  have widen (v : Local) (x : ℕ) {out} (hf : Frame m out W) (hv : v ∈ powerWrites dest) :
      Frame m (updateLocal out v x) W := by
    apply hf.trans
    have hh := updateLocal_frame out v x
    rw [preserveBase hf] at hh
    exact hh.mono (by rintro i ⟨w, hw, h⟩; simp only [List.mem_singleton] at hw; subst w; exact ⟨v,hv,h⟩)
  have hdestExp : dest ≠ .exponent := by intro he; apply hd; simp [he]
  have hdestAdd : dest ≠ .added := by intro he; apply hd; simp [he]
  have hdestFuel : dest ≠ .productFuel := by intro he; apply hd; simp [he]
  let inv (out : ℕ → ℕ) : Prop := Frame m out W ∧ localVal out .exponent ≤ N ∧
    localVal out dest = a^(N-localVal out .exponent)
  let e := getLocal .exponent
  let body := heapSequence [setLocal .added (getLocal dest), evalProduct dest (getLocal .added) (.reg 19), decLocal .exponent]
  have ready (out) (hi : inv out) : TestAllowed B out e :=
    ⟨getLocal_bounds (hi.1.spillRoom hr) (hi.2.1.trans hN), by decide⟩
  have step (k : ℕ) : HeapSpec B body
      (fun out => inv out ∧ e.eval out ≠ 0 ∧ localVal out .exponent ≤ k)
      (fun out => inv out ∧ localVal out .exponent < k) (29*a+54) := by
    rintro out ⟨⟨hframe, hle, hval⟩, hnz, hk⟩
    let r := localVal out .exponent
    let x := a^(N-r)
    have hpos : 0 < r := Nat.pos_of_ne_zero hnz
    have hroom := hframe.spillRoom hr
    have hx : x ≤ B := (Nat.pow_le_pow_right ha (Nat.sub_le ..)).trans hp
    have hprod : x*a ≤ B := by
      rw [show x*a = a^(N-r+1) by rw [pow_succ]]
      exact (Nat.pow_le_pow_right ha (by omega)).trans hp
    have hset := setLocal_exec (v := .added) (e := getLocal dest) hroom (getLocal_bounds hroom (hval.trans_le hx)) (by change (28 : ℕ) ≤ 64; decide)
    simp only [getLocal_eval, hval] at hset
    let mid := updateLocal out .added x
    have hfMid : Frame m mid W := widen .added x hframe (by simp [powerWrites])
    have hm := hfMid.spillRoom hr
    have hmVal : localVal mid .added = x := localVal_update_self hroom.1
    have hmExp : localVal mid .exponent = r := localVal_update_ne hroom.1 (by decide)
    have hmidA : (AddrExpr.reg 19).eval mid = a := preserveRadix hfMid
    have hMidProd (v i : ℕ) : Frame m (writeProduct mid dest v i) W :=
      widen dest v (widen .productFuel i hfMid (by simp [powerWrites])) (by simp [powerWrites])
    have hPF (v i : ℕ) := writeProduct_frame hm.1 dest v i
    obtain ⟨q, hq, heq⟩ := exec_evalProduct dest (getLocal .added) (.reg 19) hm hdestFuel
      (show 19 < 25 ∧ mid 19 ≤ B from ⟨by decide, hmidA.trans_le hb⟩) (by decide) (by decide)
      (fun v i => by
        have hz := (hPF v i).keepsLocal hm.1 (v := .added) (by simp [Ne.symm hdestAdd])
        exact ⟨getLocal_bounds ((hMidProd v i).spillRoom hr) (hz.trans_le (hmVal.trans_le hx)), hz⟩)
      (by simp only [getLocal_eval, hmVal, hmidA]; exact hprod)
    simp only [getLocal_eval, hmVal, hmidA] at heq hq
    let tm := writeProduct mid dest (x*a) 0
    have ht : Frame m tm W := hMidProd (x*a) 0
    have htr := ht.spillRoom hr
    have htExp : localVal tm .exponent = r := ((hPF _ _).keepsLocal hm.1 (by simp [Ne.symm hdestExp])).trans hmExp
    have he := decLocal_exec htr (htExp.trans_le (hle.trans hN)) (ha.trans_le hb)
    rw [htExp] at he
    let res := updateLocal tm .exponent (r-1)
    have hres : Frame m res W := widen .exponent (r-1) ht (by simp [powerWrites])
    have hresExp : localVal res .exponent = r-1 := localVal_update_self htr.1
    have hresDst : localVal res dest = x*a :=
      (localVal_update_ne htr.1 hdestExp).trans (writeProduct_dest hm.1)
    have hcalc : x*a = a^(N-(r-1)) := by
      rw [show N-(r-1) = N-r+1 by omega, pow_succ]
    have hrun := hset.seq (heq.seq (he.seq HeapExec.nop))
    refine ⟨res, _, ?_, hrun, ⟨hres, by rw [hresExp]; omega, by rw [hresDst, hresExp]; exact hcalc⟩, ?_⟩
    · change 8 + (q + (10 + 0)) ≤ 29*a+54
      change q ≤ 5+5+a*(4+25)+8 at hq
      omega
    · rw [hresExp]; omega
  have hbase := setLocal_exec (v := dest) (e := .lit 1) hr (show 1 ≤ B by have := hr.2; omega) (by decide)
  let mid := updateLocal m dest 1
  have hmid : Frame m mid W := widen dest 1 (Frame.refl m W) (by simp [powerWrites])
  have hcount := hc mid hmid
  have hset := setLocal_exec (v := .exponent) (hmid.spillRoom hr) hcount.1 hcDepth
  rw [hcount.2] at hset
  let start := updateLocal mid .exponent N
  have hstart := widen .exponent N hmid (by simp [powerWrites])
  have hexp : localVal start .exponent = N := localVal_update_self (hmid.spillRoom hr).1
  have hdst : localVal start dest = 1 := (localVal_update_ne (hmid.spillRoom hr).1 hdestExp).trans (localVal_update_self hr.1)
  obtain ⟨out, t, ht, hrun, hi, hz⟩ := HeapSpec.loop inv (fun out => localVal out .exponent) ready step N start
    ⟨⟨hstart, hexp.le, by simp [hexp, hdst]⟩, hexp.le⟩
  have hrun' := hbase.seq (hset.seq (hrun.seq HeapExec.nop))
  refine ⟨out, _, ?_, hrun', ?_, hi.1⟩
  · change t ≤ N*(4+(29*a+54)+2)+4+1 at ht
    rw [show 4+(29*a+54)+2 = 29*a+60 by omega] at ht
    have hs : (heapStore (spillAddress .exponent) count).len = (count.compile 26).length+4 := by
      simp [heapStore, linearCode_len, spillAddress, AddrExpr.compile]
    change 5+((heapStore (spillAddress .exponent) count).len+(t+0)) ≤ _
    rw [hs]; omega
  · simpa only [show localVal out .exponent = 0 from hz, Nat.sub_zero] using hi.2.2
private def onInterval (base len j : ℕ) : Prop := base ≤ j ∧ j < base + len

private theorem Frame.intervalRead {m out : ℕ → ℕ} {W : ℕ → Prop} {base len : ℕ}
    (h : Frame m out W) (hdis : ∀ i < len, ¬ W (base+i)) : ∀ i < len, out (base+i) = m (base+i) :=
  fun i hi => h _ (hdis i hi)

set_option maxHeartbeats 1000000 in
private theorem exec_fillLocalArray {B : ℕ} {m : ℕ → ℕ} (scan baseLocal : Local)
    (upper : AddrExpr) (N base value : ℕ) (hr : SpillRoom B m) (hne : scan ≠ baseLocal)
    (hbase : localVal m baseLocal = base) (hb : m 24+64 ≤ base) (hend : base+N ≤ B)
    (hvalue : value ≤ B) (hd : 25+max upper.depth 3 ≤ 64)
    (hu : ∀ out, Frame m out (fun i => localsWritten (m 24) [scan] i ∨ onInterval base N i) →
      upper.bounds out B ∧ upper.eval out = N) :
    ∃ out t, t ≤ N*(((upper .-. getLocal scan).compile 25).length+25) +
        ((upper .-. getLocal scan).compile 25).length+6 ∧
      HeapExec B (loopRange scan upper (setIndex (getLocal baseLocal) (getLocal scan) (.lit value))) m out t ∧
      (∀ j < N, out (base+j) = value) ∧ localVal out scan = N ∧
      Frame m out (fun i => localsWritten (m 24) [scan] i ∨ onInterval base N i) := by
  let W : ℕ → Prop := fun i => localsWritten (m 24) [scan] i ∨ onInterval base N i
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ ∀ p < j, s (base+p) = value
  have h24 : ∀ s, Frame m s W → s 24 = m 24 := by
    intro s hf
    apply hf
    have hx := hr.1
    rintro (⟨v, _, hv⟩ | ⟨hl, _⟩) <;> omega
  have hroom : ∀ j s, Inv j s → SpillRoom B s := by
    intro j s hs; unfold SpillRoom; rw [h24 s hs.1]; exact hr
  have hbl : ∀ s, Frame m s W → localVal s baseLocal = base := by
    intro s h
    unfold localVal at hbase ⊢
    rw [h24 s h, h _ ?_, hbase]
    rintro (⟨v, hv, he⟩ | ⟨hl, _⟩)
    · simp only [List.mem_singleton] at hv; subst v
      exact hne (local_ctorIdx_inj (Nat.add_left_cancel he)).symm
    · have := local_ctorIdx_lt baseLocal; omega
  have setScan {j : ℕ} (s : ℕ → ℕ) (hs : Inv j s) (x : ℕ) : Inv j (updateLocal s scan x) := by
    have hh := updateLocal_frame s scan x
    rw [h24 s hs.1] at hh
    refine ⟨hs.1.trans (hh.mono fun _ hp => Or.inl hp), fun p hp => ?_⟩
    exact (hh _ (by rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega)).trans (hs.2 p hp)
  have hstep : ∀ j < N, ∀ s, Inv j s → localVal s scan = j →
      ∃ out t, t ≤ 13 ∧ HeapExec B (setIndex (getLocal baseLocal) (getLocal scan) (.lit value)) s out t ∧
      Inv (j+1) out ∧ localVal out scan = j := by
    intro j hj s hs hv
    let addr := getLocal baseLocal .+. getLocal scan
    have he : addr.eval s = base+j := by change localVal s baseLocal + localVal s scan = _; rw [hbl s hs.1, hv]
    have hB : addr.bounds s B := by
      refine ⟨getLocal_bounds (hroom j s hs) ((hbl s hs.1).trans_le (by omega)),
        getLocal_bounds (hroom j s hs) (hv.trans_le (by omega)), ?_⟩
      change addr.eval s ≤ B; rw [he]; omega
    have hd' : 25+addr.depth ≤ 64 := by change (28 : ℕ) ≤ 64; decide
    have hlow : 64 ≤ addr.eval s := by rw [he]; omega
    have h := HeapExec.put (a := addr) (v := .lit value) ⟨hB, hd'⟩ ⟨hvalue, by change (27 : ℕ) ≤ 64; decide⟩ hlow
    rw [he] at h
    let out := Function.update s (base+j) value
    have hf : Frame s out W := fun i hi => Function.update_of_ne (by
      intro hh; apply hi; right; unfold onInterval; omega) ..
    have hh := hs.1.trans hf
    refine ⟨out, _, (show (11 : ℕ) ≤ 13 by decide), h, ⟨hh, ?_⟩, ?_⟩
    · intro p hp
      by_cases eq : p = j
      · subst p; exact Function.update_self ..
      · exact (Function.update_of_ne (by omega) ..).trans (hs.2 p (by omega))
    · unfold localVal
      rw [h24 out hh, ← h24 s hs.1]
      exact (Function.update_of_ne (by have := local_ctorIdx_lt scan; have := h24 s hs.1; omega) ..).trans hv
  have run := exec_loopRange scan upper (setIndex (getLocal baseLocal) (getLocal scan) (.lit value)) Inv
    (by omega) hd hroom (fun _ s hs => hu s hs.1) (fun s hs => setScan s hs 0) hstep
    (fun j _ s hs _ => setScan s hs (j+1))
  obtain ⟨out, t, ht, he, hf, hv⟩ := run m ⟨Frame.refl m W, by omega⟩
  exact ⟨out, t, by simpa only [show 13+10+2 = (25 : ℕ) by decide, Nat.add_assoc] using ht, he, hf.2, hv, hf.1⟩
private theorem Frame.belowLocal {m out : ℕ → ℕ} {vs : List Local}
    (h : Frame m out (localsWritten (m 24) vs)) : Frame m out (fun i => m 24 ≤ i) :=
  h.mono (by rintro _ ⟨_, _, rfl⟩; omega)

private theorem Frame.spillRoomBelow {m out : ℕ → ℕ} {B : ℕ} (h : Frame m out (fun i => m 24 ≤ i))
    (hr : SpillRoom B m) : SpillRoom B out := by
  have hlo := hr.1
  unfold SpillRoom
  rw [h 24 (by omega)]
  exact hr

private theorem Frame.chainBelow {m mid out : ℕ → ℕ} (h : Frame m mid (fun i => m 24 ≤ i))
    (hr : 64 ≤ m 24) (h' : Frame mid out (fun i => mid 24 ≤ i)) : Frame m out (fun i => m 24 ≤ i) := by
  have he := h 24 (by omega)
  rw [he] at h'
  exact h.trans h'

private theorem exec_setLocal_at {B : ℕ} {m : ℕ → ℕ} {v : Local} {e : AddrExpr} {x : ℕ}
    (hr : SpillRoom B m) (he : e.bounds m B) (hd : 26+e.depth ≤ 64) (hx : e.eval m = x) :
    HeapExec B (setLocal v e) m (updateLocal m v x) ((heapStore (spillAddress v) e).len) :=
  hx ▸ setLocal_exec hr he hd

private theorem exec_setLocal_localAdd {B : ℕ} {m : ℕ → ℕ} {dest u v : Local} {x y : ℕ}
    (hr : SpillRoom B m) (hu : localVal m u = x) (hv : localVal m v = y) (hs : x+y ≤ B) :
    HeapExec B (setLocal dest (getLocal u .+. getLocal v)) m (updateLocal m dest (x+y)) 13 := by
  apply exec_setLocal_at hr
  · refine ⟨getLocal_bounds hr (hu.trans_le (by omega)), getLocal_bounds hr (hv.trans_le (by omega)), ?_⟩
    simpa only [getLocal_eval, hu, hv] using hs
  · change (29 : ℕ) ≤ 64; decide
  · change localVal m u + localVal m v = _; rw [hu, hv]

private theorem exec_setLocal_localReg {B : ℕ} {m : ℕ → ℕ} {dest u : Local} {reg x y : ℕ}
    (hr : SpillRoom B m) (hu : localVal m u = x) (hv : m reg = y) (hreg : reg < 25) (hs : x+y ≤ B) :
    HeapExec B (setLocal dest (getLocal u .+. .reg reg)) m (updateLocal m dest (x+y)) 10 := by
  apply exec_setLocal_at hr
  · refine ⟨getLocal_bounds hr (hu.trans_le (by omega)), ⟨hreg, hv.trans_le (by omega)⟩, ?_⟩
    change localVal m u + m reg ≤ B; rwa [hu, hv]
  · change (28 : ℕ) ≤ 64; decide
  · change localVal m u + m reg = _; rw [hu, hv]

private theorem exec_setLocal_reg {B : ℕ} {m : ℕ → ℕ} {dest : Local} {reg x : ℕ}
    (hr : SpillRoom B m) (hv : m reg = x) (hreg : reg < 25) (hB : x ≤ B) :
    HeapExec B (setLocal dest (.reg reg)) m (updateLocal m dest x) 5 :=
  exec_setLocal_at hr ⟨hreg, hv.trans_le hB⟩ (by change (27 : ℕ) ≤ 64; decide) hv

private theorem exec_product_localReg {B : ℕ} {m : ℕ → ℕ} {dest src : Local} {reg x y : ℕ}
    (hr : SpillRoom B m) (hx : localVal m src = x) (hy : m reg = y) (hreg : reg < 25)
    (hsrc : src ∉ [.productFuel, dest]) (hdest : dest ≠ .productFuel)
    (hX : x ≤ B) (hY : y ≤ B) (hXY : x*y ≤ B) :
    ∃ t, t ≤ 29*y+18 ∧ HeapExec B (evalProduct dest (getLocal src) (.reg reg)) m (writeProduct m dest (x*y) 0) t := by
  obtain ⟨t, ht, h⟩ := exec_evalProduct dest (getLocal src) (.reg reg) hr hdest
    ⟨hreg, hy.trans_le hY⟩ (by change (27 : ℕ) ≤ 64; decide) (by change (29 : ℕ) ≤ 64; decide)
    (fun v i => by
      have hf := writeProduct_frame hr.1 dest v i
      have hval := hf.keepsLocal hr.1 hsrc
      exact ⟨getLocal_bounds (hf.spillRoom hr) (hval.trans_le (hx.trans_le hX)), hval⟩)
    (by simpa only [getLocal_eval, hx, show (AddrExpr.reg reg).eval m = y from hy] using hXY)
  change t ≤ 5 + 5 + m reg * (4+25) + 8 at ht
  rw [hy] at ht
  exact ⟨t, by omega, by simpa only [getLocal_eval, hx, show (AddrExpr.reg reg).eval m = y from hy] using h⟩

private structure ArrayPlan where
  heap : ℕ
  vertices : ℕ
  bags : ℕ
  capacity : ℕ

private def ArrayPlan.active (p : ArrayPlan) : ℕ := p.heap+64
private def ArrayPlan.table (p : ArrayPlan) : ℕ := p.active+p.bags
private def ArrayPlan.msg (p : ArrayPlan) : ℕ := p.table+p.capacity*p.bags
private def ArrayPlan.rank (p : ArrayPlan) : ℕ := p.msg+p.capacity
private def ArrayPlan.color (p : ArrayPlan) : ℕ := p.rank+p.vertices
private def ArrayPlan.mask (p : ArrayPlan) : ℕ := p.color+p.vertices
private def ArrayPlan.stop (p : ArrayPlan) : ℕ := p.mask+p.vertices

private structure ArraysAt (p : ArrayPlan) (m : ℕ → ℕ) : Prop where
  heap : m 24 = p.heap
  nReg : m 16 = p.vertices
  bReg : m 20 = p.bags
  cap : localVal m .capacity = p.capacity
  active : localVal m .activeBase = p.active
  table : localVal m .bagTable = p.table
  msg : localVal m .messageBase = p.msg
  rank : localVal m .rankBase = p.rank
  color : localVal m .colorBase = p.color
  mask : localVal m .maskBase = p.mask

set_option maxHeartbeats 1600000 in
private theorem exec_allocateTables {B : ℕ} {m : ℕ → ℕ} (p : ArrayPlan)
    (hheap : m 24 = p.heap) (h16 : m 16 = p.vertices) (h20 : m 20 = p.bags)
    (hcap : p.capacity = m 19 ^ m 23) (ha : 0 < m 19) (haB : m 19 ≤ B) (h23 : m 23 ≤ B)
    (hpos : 64 ≤ p.heap) (hB : p.stop ≤ B) :
    ∃ out t, t ≤ m 23*(29*m 19+60)+70*p.bags+130 ∧
      HeapExec B allocateTables m out t ∧ ArraysAt p out ∧ localVal out .remaining = p.bags ∧
      (∀ j < p.bags, out (p.active+j) = 1) ∧ Frame m out (fun i => p.heap ≤ i) := by
  have hs := hB
  simp only [ArrayPlan.stop, ArrayPlan.mask, ArrayPlan.color, ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active] at hs
  have hAB : p.active ≤ B := by unfold ArrayPlan.active; omega
  have hr : SpillRoom B m := ⟨by omega, by unfold ArrayPlan.active at hAB; omega⟩
  have hcB : p.capacity ≤ B := by omega
  have hnB : p.vertices ≤ B := by omega
  have hbB : p.bags ≤ B := by omega
  have hpB : p.capacity*p.bags ≤ B := by omega
  have htabB : p.table ≤ B := by simp only [ArrayPlan.table, ArrayPlan.active]; omega
  have hmsgB : p.msg ≤ B := by simp only [ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active]; omega
  have hRankB : p.rank ≤ B := by simp only [ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active]; omega
  have hColorB : p.color ≤ B := by simp only [ArrayPlan.color, ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active]; omega
  have hMaskB : p.mask ≤ B := by dsimp only [ArrayPlan.stop] at hB; omega
  obtain ⟨a, ta, hta, heA, hac, hfa⟩ := exec_radixPower .capacity (.reg 23) (m 19) (m 23) hr (by omega) haB rfl h23
    (hcap ▸ hcB) (by decide) (by decide) (fun out h => by
      have he := h.belowLocal 23 (by omega)
      exact ⟨⟨by decide, he.trans_le h23⟩, he⟩)
  have hfa := hfa.belowLocal
  have hAroom := hfa.spillRoomBelow hr
  have hA24 := (hfa 24 (by omega)).trans hheap
  have hA20 := (hfa 20 (by omega)).trans h20
  have hAC : localVal a .capacity = p.capacity := hac.trans hcap.symm
  let b := updateLocal a .activeBase p.active
  have hAroomHi := hAroom.2
  have hAroomLo := hAroom.1
  have heB : HeapExec B (setLocal .activeBase (.reg 24 .+. .lit 64)) a b 7 := by
    apply exec_setLocal_at hAroom
    · exact ⟨⟨by decide, by omega⟩, (show 64 ≤ B by omega), (show a 24+64 ≤ B from hAroomHi)⟩
    · decide
    · change a 24+64 = p.active; simp [hA24, ArrayPlan.active]
  have hBroom := hAroom.update .activeBase p.active
  have hB20 : b 20 = p.bags := (updateLocal_apply_of_ne (m := a) (v := .activeBase) (by omega)).trans hA20
  have hBA : localVal b .activeBase = p.active := localVal_update_self hAroom.1
  have hBC : localVal b .capacity = p.capacity := (localVal_update_ne hAroom.1 (by decide)).trans hAC
  let c := updateLocal b .bagTable p.table
  have heC : HeapExec B (setLocal .bagTable (getLocal .activeBase .+. .reg 20)) b c 10 :=
    exec_setLocal_localReg hBroom hBA hB20 (by decide) htabB
  have hCroom := hBroom.update .bagTable p.table
  have hb24 : b 24 = a 24 := updateLocal_base hAroom.1
  have hC20 : c 20 = p.bags := (updateLocal_apply_of_ne (m := b) (v := .bagTable) (by have := hBroom.1; omega)).trans hB20
  have hCC : localVal c .capacity = p.capacity := (localVal_update_ne hBroom.1 (by decide)).trans hBC
  have hCT : localVal c .bagTable = p.table := localVal_update_self hBroom.1
  let d := writeProduct c .added (p.capacity*p.bags) 0
  obtain ⟨td, htd, heD⟩ := exec_product_localReg (dest := .added) hCroom hCC hC20 (by decide)
    (by decide) (by decide) hcB hbB hpB
  have hfd := writeProduct_frame hCroom.1 .added (p.capacity*p.bags) 0
  have hDroom := hfd.spillRoom hCroom
  let e := updateLocal d .messageBase p.msg
  have heE : HeapExec B (setLocal .messageBase (getLocal .bagTable .+. getLocal .added)) d e 13 :=
    exec_setLocal_localAdd hDroom ((hfd.keepsLocal hCroom.1 (by decide)).trans hCT)
      (writeProduct_dest hCroom.1) hmsgB
  have hEroom := hDroom.update .messageBase p.msg
  let f := updateLocal e .rankBase p.rank
  have hEC : localVal e .capacity = p.capacity :=
    (localVal_update_ne hDroom.1 (by decide)).trans ((hfd.keepsLocal hCroom.1 (by decide)).trans hCC)
  have heF : HeapExec B (setLocal .rankBase (getLocal .messageBase .+. getLocal .capacity)) e f 13 :=
    exec_setLocal_localAdd hEroom (localVal_update_self hDroom.1) hEC hRankB
  have hFroom := hEroom.update .rankBase p.rank
  have hpre := heA.seq (heB.seq (heC.seq (heD.seq (heE.seq heF))))
  have hF16 : f 16 = p.vertices := (hpre.preservesRegisters 16 (by decide)).trans h16
  let g := updateLocal f .colorBase p.color
  have heG : HeapExec B (setLocal .colorBase (getLocal .rankBase .+. .reg 16)) f g 10 :=
    exec_setLocal_localReg hFroom (localVal_update_self hEroom.1) hF16 (by decide) hColorB
  have hGroom := hFroom.update .colorBase p.color
  have hG16 : g 16 = p.vertices := (heG.preservesRegisters 16 (by decide)).trans hF16
  let j := updateLocal g .maskBase p.mask
  have heJ : HeapExec B (setLocal .maskBase (getLocal .colorBase .+. .reg 16)) g j 10 :=
    exec_setLocal_localReg hGroom (localVal_update_self hFroom.1) hG16 (by decide) hMaskB
  have hJroom := hGroom.update .maskBase p.mask
  have hePrefix := heA.seq (heB.seq (heC.seq (heD.seq (heE.seq (heF.seq (heG.seq heJ))))))
  have hJ24 := (hePrefix.preservesRegisters 24 (by decide)).trans hheap
  have hJ20 := (hePrefix.preservesRegisters 20 (by decide)).trans h20
  have hfJ : Frame m j (fun i => m 24 ≤ i) := by
    have hb := hfa.chainBelow hr.1 (updateLocal_frame a .activeBase p.active).belowLocal
    have hc := hb.chainBelow hr.1 (updateLocal_frame b .bagTable p.table).belowLocal
    have hd := hc.chainBelow hr.1 hfd.belowLocal
    have he := hd.chainBelow hr.1 (updateLocal_frame d .messageBase p.msg).belowLocal
    have hf := he.chainBelow hr.1 (updateLocal_frame e .rankBase p.rank).belowLocal
    have hg := hf.chainBelow hr.1 (updateLocal_frame f .colorBase p.color).belowLocal
    exact hg.chainBelow hr.1 (updateLocal_frame g .maskBase p.mask).belowLocal
  have unchanged (v : Local) (hvA : v ≠ .added) (hvP : v ≠ .productFuel) : localVal d v = localVal c v :=
    hfd.keepsLocal hCroom.1 (by simp [hvA, hvP])
  have hJA : localVal j .activeBase = p.active := by
    change localVal (updateLocal g .maskBase p.mask) .activeBase = _
    rw [localVal_update_ne hGroom.1 (by decide)]
    change localVal (updateLocal f .colorBase p.color) .activeBase = _
    rw [localVal_update_ne hFroom.1 (by decide)]
    change localVal (updateLocal e .rankBase p.rank) .activeBase = _
    rw [localVal_update_ne hEroom.1 (by decide)]
    change localVal (updateLocal d .messageBase p.msg) .activeBase = _
    rw [localVal_update_ne hDroom.1 (by decide), unchanged .activeBase (by decide) (by decide)]
    exact (localVal_update_ne hBroom.1 (by decide)).trans hBA
  have heAct : j 24+64 ≤ p.active := by simp [hJ24, ArrayPlan.active]
  obtain ⟨l, tl, htl, heL, hlActive, _, hFL⟩ := exec_fillLocalArray .scan .activeBase (.reg 20)
    p.bags p.active 1 hJroom (by decide) hJA heAct htabB (by omega) (by decide) (fun out h => by
      have hh : out 20 = p.bags := (h 20 (by
        change ¬ (localsWritten (j 24) [.scan] 20 ∨ onInterval p.active p.bags 20)
        rintro (⟨v, hv, he⟩ | ⟨he, _⟩) <;> omega)).trans hJ20
      exact ⟨⟨by decide, hh.trans_le hbB⟩, hh⟩)
  have hL24 := (heL.preservesRegisters 24 (by decide)).trans hJ24
  have hL20 := (heL.preservesRegisters 20 (by decide)).trans hJ20
  have hLroom : SpillRoom B l := ⟨by omega, by omega⟩
  let out := updateLocal l .remaining p.bags
  have heOut : HeapExec B (setLocal .remaining (.reg 20)) l out 5 := exec_setLocal_reg hLroom hL20 (by decide) hbB
  have he := heA.seq (heB.seq (heC.seq (heD.seq (heE.seq (heF.seq (heG.seq (heJ.seq (heL.seq (heOut.seq HeapExec.nop)))))))))
  have fromJ (v : Local) (hs : v ≠ .scan) (hr' : v ≠ .remaining) : localVal out v = localVal j v := by
    rw [localVal_update_ne hLroom.1 hr']
    unfold localVal
    rw [hL24, ← hJ24]
    apply hFL
    rintro (⟨w, hw, he⟩ | ⟨he, _⟩)
    · simp only [List.mem_singleton] at hw; subst w
      exact hs (local_ctorIdx_inj (Nat.add_left_cancel he))
    · have := local_ctorIdx_lt v; omega
  have hregs : ∀ i < 25, out i = m i := he.preservesRegisters
  have hfr : Frame m out (fun i => p.heap ≤ i) := by
    rw [← hheap]
    apply hfJ.chainBelow hr.1
    have hfL : Frame j l (fun i => j 24 ≤ i) := hFL.mono (by
      intro i hi
      change localsWritten (j 24) [.scan] i ∨ onInterval p.active p.bags i at hi
      rcases hi with ⟨v, hv, he⟩ | ⟨he, _⟩ <;> omega)
    exact hfL.chainBelow hJroom.1 (updateLocal_frame l .remaining p.bags).belowLocal
  refine ⟨out, _, ?_, he, ⟨(hregs 24 (by decide)).trans hheap, (hregs 16 (by decide)).trans h16,
    (hregs 20 (by decide)).trans h20, ?_, (fromJ .activeBase (by decide) (by decide)).trans hJA,
    ?_, ?_, ?_, ?_, ?_⟩, localVal_update_self hLroom.1, ?_, by simpa only [hheap] using hfr⟩
  · change ta ≤ m 23*(29*m 19+60)+1+16 at hta
    change tl ≤ p.bags*(6+25)+6+6 at htl
    change ta+(7+(10+(td+(13+(13+(10+(10+(tl+(5+0))))))))) ≤ _
    omega
  · rw [fromJ .capacity (by decide) (by decide)]
    exact (localVal_update_ne hGroom.1 (by decide)).trans ((localVal_update_ne hFroom.1 (by decide)).trans
      ((localVal_update_ne hEroom.1 (by decide)).trans hEC))
  · rw [fromJ .bagTable (by decide) (by decide)]
    exact (localVal_update_ne hGroom.1 (by decide)).trans ((localVal_update_ne hFroom.1 (by decide)).trans
      ((localVal_update_ne hEroom.1 (by decide)).trans ((localVal_update_ne hDroom.1 (by decide)).trans
        ((unchanged .bagTable (by decide) (by decide)).trans hCT))))
  · rw [fromJ .messageBase (by decide) (by decide)]
    exact (localVal_update_ne hGroom.1 (by decide)).trans ((localVal_update_ne hFroom.1 (by decide)).trans
      ((localVal_update_ne hEroom.1 (by decide)).trans (localVal_update_self hDroom.1)))
  · rw [fromJ .rankBase (by decide) (by decide)]
    exact (localVal_update_ne hGroom.1 (by decide)).trans ((localVal_update_ne hFroom.1 (by decide)).trans
      (localVal_update_self hEroom.1))
  · rw [fromJ .colorBase (by decide) (by decide)]
    exact (localVal_update_ne hGroom.1 (by decide)).trans (localVal_update_self hFroom.1)
  · rw [fromJ .maskBase (by decide) (by decide)]
    exact localVal_update_self hGroom.1
  · intro i hi
    change updateLocal l .remaining p.bags (p.active+i) = 1
    rw [updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.remaining; omega)]
    exact hlActive i hi
private def scratchWrites (base : ℕ) (vs : List Local) (first len i : ℕ) : Prop :=
  localsWritten base vs i ∨ onInterval first len i

private theorem Frame.composeScratch {m mid out : ℕ → ℕ} {vs ws us : List Local} {base len : ℕ}
    (h : Frame m mid (scratchWrites (m 24) vs base len))
    (h' : Frame mid out (scratchWrites (mid 24) ws base len)) (h24 : mid 24 = m 24)
    (hv : ∀ v ∈ vs, v ∈ us) (hw : ∀ v ∈ ws, v ∈ us) :
    Frame m out (scratchWrites (m 24) us base len) := by
  rw [h24] at h'
  exact (h.mono (by
    rintro i (⟨v, hh, he⟩ | hh); exact Or.inl ⟨v,hv v hh,he⟩; exact Or.inr hh)).trans
    (h'.mono (by rintro i (⟨v, hh, he⟩ | hh); exact Or.inl ⟨v,hw v hh,he⟩; exact Or.inr hh))

private theorem Frame.scratchLocal {m out : ℕ → ℕ} {vs : List Local} {base len : ℕ} {v : Local}
    (h : Frame m out (scratchWrites (m 24) vs base len)) (hr : 64 ≤ m 24) (hb : m 24+64 ≤ base)
    (hv : v ∉ vs) : localVal out v = localVal m v := by
  have h24 := h 24 (by rintro (⟨w, _, he⟩ | ⟨hl, _⟩) <;> omega)
  unfold localVal
  rw [h24]
  apply h
  rintro (⟨w, hw, he⟩ | ⟨hl, _⟩)
  · exact hv (local_ctorIdx_inj (Nat.add_left_cancel he) ▸ hw)
  · have := local_ctorIdx_lt v; omega

private theorem exec_setLocal_fromLocal {B : ℕ} {m : ℕ → ℕ} {dest v : Local} {x : ℕ}
    (hr : SpillRoom B m) (hx : localVal m v = x) (hB : x ≤ B) :
    HeapExec B (setLocal dest (getLocal v)) m (updateLocal m dest x) 8 :=
  exec_setLocal_at hr (getLocal_bounds hr (hx.trans_le hB)) (by change (28 : ℕ) ≤ 64; decide) hx

private theorem exec_setLocal_indirect {B : ℕ} {m : ℕ → ℕ} {dest v : Local} {ptr x : ℕ}
    (hr : SpillRoom B m) (hp : localVal m v = ptr) (hx : m ptr = x)
    (hlo : 64 ≤ ptr) (hB : ptr ≤ B) (hX : x ≤ B) :
    HeapExec B (setLocal dest (.read (getLocal v))) m (updateLocal m dest x) 9 := by
  apply exec_setLocal_at hr
  · refine ⟨getLocal_bounds hr (hp.trans_le hB), ?_, ?_⟩
    · simpa only [getLocal_eval, hp] using hlo
    · simpa only [getLocal_eval, hp, hx] using hX
  · change (28 : ℕ) ≤ 64; decide
  · change m (localVal m v) = x; rw [hp, hx]

private theorem exec_setLocal_regIndex {B : ℕ} {m : ℕ → ℕ} {dest v : Local} {r base index x : ℕ}
    (hr : SpillRoom B m) (hb : m r = base) (hreg : r < 25) (hi : localVal m v = index)
    (hx : m (base+index) = x) (hlo : 64 ≤ base+index) (hp : base+index ≤ B) (hX : x ≤ B) :
    HeapExec B (setLocal dest (atIndex (.reg r) (getLocal v))) m (updateLocal m dest x) 11 := by
  apply exec_setLocal_at hr
  · refine ⟨⟨⟨hreg, hb.trans_le (by omega)⟩, getLocal_bounds hr (hi.trans_le (by omega)), ?_⟩, ?_, ?_⟩
    · change m r + localVal m v ≤ B; rwa [hb, hi]
    · change 64 ≤ m r + localVal m v; rwa [hb, hi]
    · change m (m r+localVal m v) ≤ B; rwa [hb, hi, hx]
  · change (29 : ℕ) ≤ 64; decide
  · change m (m r+localVal m v) = x; rwa [hb, hi]

private theorem exec_product_localLocal {B : ℕ} {m : ℕ → ℕ} {dest src idx : Local} {x y : ℕ}
    (hr : SpillRoom B m) (hx : localVal m src = x) (hy : localVal m idx = y)
    (hsrc : src ∉ [.productFuel, dest]) (hdest : dest ≠ .productFuel)
    (hX : x ≤ B) (hY : y ≤ B) (hXY : x*y ≤ B) :
    ∃ t, t ≤ 29*y+21 ∧ HeapExec B (evalProduct dest (getLocal src) (getLocal idx)) m (writeProduct m dest (x*y) 0) t := by
  obtain ⟨t, ht, h⟩ := exec_evalProduct dest (getLocal src) (getLocal idx) hr hdest
    (getLocal_bounds hr (hy.trans_le hY)) (by change (28 : ℕ) ≤ 64; decide) (by change (29 : ℕ) ≤ 64; decide)
    (fun v i => by
      have hf := writeProduct_frame hr.1 dest v i
      have hval := hf.keepsLocal hr.1 hsrc
      exact ⟨getLocal_bounds (hf.spillRoom hr) (hval.trans_le (hx.trans_le hX)), hval⟩)
    (by simpa only [getLocal_eval, hx, hy] using hXY)
  change t ≤ 8 + 5 + localVal m idx * (4+25) + 8 at ht
  rw [hy] at ht
  exact ⟨t, by omega, by simpa only [getLocal_eval, hx, hy] using h⟩

private def prepareWrites : List Local :=
  [.bagPtr, .vertexCount, .stateCount, .exponent, .added, .productFuel, .tablePtr, .scan]

private structure BagHeader (p : ArrayPlan) (m : ℕ → ℕ) (bag index ptr : ℕ) (vertices : List ℕ) : Prop where
  selected : localVal m .bag = bag
  bag_lt : bag < p.bags
  lookup : m (m 22+bag) = ptr
  lookup_lo : 64 ≤ m 22+bag
  lookup_hi : m 22+bag < p.heap
  ptr_lo : 64 ≤ ptr
  ptr_hi : ptr+1+vertices.length ≤ p.heap
  count : m ptr = vertices.length
  row : readSlice m (ptr+1) vertices
  len_le : vertices.length ≤ p.vertices
  max_le : vertices.length ≤ m 23
  radix_pos : 0 < m 19
  cap : p.capacity = m 19 ^ m 23
  index_eq : index = p.table+p.capacity*bag

private structure BagPrepared (p : ArrayPlan) (m : ℕ → ℕ) (table ptr : ℕ) (vertices : List ℕ) : Prop where
  bagPtr : localVal m .bagPtr = ptr+1
  count : localVal m .vertexCount = vertices.length
  stateCount : localVal m .stateCount = m 19 ^ vertices.length
  tablePtr : localVal m .tablePtr = table
  ranks : ∀ j < vertices.length, m (p.rank+j) = 0

set_option maxHeartbeats 1800000 in
private theorem exec_prepareBag {B : ℕ} {m : ℕ → ℕ} {p : ArrayPlan} {bag table ptr : ℕ} {vs : List ℕ}
    (hr : SpillRoom B m) (hp : ArraysAt p m) (hb : BagHeader p m bag table ptr vs)
    (hBZ : p.stop ≤ B) (haB : m 19 ≤ B) :
    ∃ out t, t ≤ vs.length*(29*m 19+100)+30*bag+130 ∧ HeapExec B prepareBag m out t ∧
      BagPrepared p out table ptr vs ∧ Frame m out (scratchWrites (m 24) prepareWrites p.rank vs.length) := by
  let W := scratchWrites (m 24) prepareWrites p.rank vs.length
  have hstop := hBZ
  simp only [ArrayPlan.stop, ArrayPlan.mask, ArrayPlan.color, ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active] at hstop
  have hRb : m 24+64 ≤ p.rank := by simp only [ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active, hp.heap]; omega
  have hRend : p.rank+vs.length ≤ B := by
    have := hb.len_le
    simp only [ArrayPlan.rank, ArrayPlan.msg, ArrayPlan.table, ArrayPlan.active]
    omega
  have hP : p.heap ≤ B := by omega
  have hpb := hb.ptr_hi
  have hCapacity : p.capacity ≤ B := by omega
  have hStates : m 19 ^ vs.length ≤ B := by
    have h := Nat.pow_le_pow_right hb.radix_pos hb.max_le
    rw [← hb.cap] at h
    exact h.trans hCapacity
  have hSize : vs.length ≤ B := by omega
  have hBag : bag ≤ B := by have := hb.bag_lt; omega
  have hProd : p.capacity*bag ≤ B :=
    (Nat.mul_le_mul_left _ hb.bag_lt.le).trans (by omega)
  have hTable : table ≤ B := by
    rw [hb.index_eq]
    have := Nat.mul_le_mul_left p.capacity hb.bag_lt.le
    simp only [ArrayPlan.table, ArrayPlan.active]
    omega
  have hW24 {out} (hf : Frame m out W) : out 24 = m 24 :=
    hf 24 (by have := hr.1; rintro (⟨w, _, he⟩ | ⟨he, _⟩) <;> omega)
  have hRoom {out} (hf : Frame m out W) : SpillRoom B out := by
    unfold SpillRoom; rw [hW24 hf]; exact hr
  have hAdd {out} (hf : Frame m out W) (v : Local) (x : ℕ) (hv : v ∈ prepareWrites) :
      Frame m (updateLocal out v x) W := by
    apply hf.trans
    have h := updateLocal_frame out v x
    rw [hW24 hf] at h
    apply h.mono
    rintro i ⟨w, hw, hi⟩
    simp only [List.mem_singleton] at hw
    subst w
    exact Or.inl ⟨v, hv, hi⟩
  have hProdFrame {out} (hf : Frame m out W) (x : ℕ) : Frame m (writeProduct out .tablePtr x 0) W :=
    hAdd (hAdd hf .productFuel 0 (by simp [prepareWrites])) .tablePtr x (by simp [prepareWrites])
  let a := updateLocal m .bagPtr ptr
  have heA : HeapExec B (setLocal .bagPtr (atIndex (.reg 22) (getLocal .bag))) m a 11 :=
    exec_setLocal_regIndex hr rfl (by decide) hb.selected hb.lookup hb.lookup_lo
      (hb.lookup_hi.le.trans hP) (by omega)
  have hfA := hAdd (Frame.refl m W) .bagPtr ptr (by simp [prepareWrites])
  let b := updateLocal a .vertexCount vs.length
  have haPtr : localVal a .bagPtr = ptr := localVal_update_self hr.1
  have haCount : a ptr = vs.length := by
    change updateLocal m .bagPtr ptr ptr = _
    rw [updateLocal_apply_of_ne (by have := hb.ptr_hi; have := hp.heap; omega), hb.count]
  have heB : HeapExec B (setLocal .vertexCount (.read (getLocal .bagPtr))) a b 9 :=
    exec_setLocal_indirect (hRoom hfA) haPtr haCount hb.ptr_lo (by omega) hSize
  have hfB := hAdd hfA .vertexCount vs.length (by simp [prepareWrites])
  have hBPtr : localVal b .bagPtr = ptr := (localVal_update_ne (hRoom hfA).1 (by decide)).trans haPtr
  have hBCount : localVal b .vertexCount = vs.length := localVal_update_self (hRoom hfA).1
  have heC := incLocal_exec (v := .bagPtr) (hRoom hfB) (by rw [hBPtr]; omega)
  rw [hBPtr] at heC
  let c := updateLocal b .bagPtr (ptr+1)
  have hfC := hAdd hfB .bagPtr (ptr+1) (by simp [prepareWrites])
  have hCCount : localVal c .vertexCount = vs.length := (localVal_update_ne (hRoom hfB).1 (by decide)).trans hBCount
  have hCPtr : localVal c .bagPtr = ptr+1 := localVal_update_self (hRoom hfB).1
  have hePrefix := heA.seq (heB.seq heC)
  have hC19 := hePrefix.preservesRegisters 19 (by decide)
  obtain ⟨d, td, htd, heD, hDState, hfD'⟩ := exec_radixPower .stateCount (getLocal .vertexCount) (m 19) vs.length
    (hRoom hfC) hb.radix_pos haB hC19 hSize hStates (by decide) (by decide) (fun mid hh => by
      have hh' := (hh.keepsLocal (hRoom hfC).1 (v := .vertexCount) (by decide)).trans hCCount
      exact ⟨getLocal_bounds (hh.spillRoom (hRoom hfC)) (hh'.trans_le hSize), hh'⟩)
  have hfD : Frame m d W := by
    apply hfC.trans
    have hh := hfD'
    rw [hW24 hfC] at hh
    apply hh.mono
    rintro i ⟨v, hv, he⟩
    refine Or.inl ⟨v, ?_, he⟩
    simp only [powerWrites, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hDcap := (hfD.scratchLocal hr.1 hRb (v := .capacity) (by decide)).trans hp.cap
  have hDbag := (hfD.scratchLocal hr.1 hRb (v := .bag) (by decide)).trans hb.selected
  let e := writeProduct d .tablePtr (p.capacity*bag) 0
  obtain ⟨te, hte, heE⟩ := exec_product_localLocal (dest := .tablePtr) (src := .capacity) (idx := .bag)
    (hRoom hfD) hDcap hDbag (by decide) (by decide) hCapacity hBag hProd
  have hfE := hProdFrame hfD (p.capacity*bag)
  let f := updateLocal e .tablePtr table
  have hET : localVal e .tablePtr = p.capacity*bag := writeProduct_dest (hRoom hfD).1
  have hEB : localVal e .bagTable = p.table := (hfE.scratchLocal hr.1 hRb (by decide)).trans hp.table
  have heF : HeapExec B (setLocal .tablePtr (getLocal .tablePtr .+. getLocal .bagTable)) e f 13 := by
    change HeapExec B _ e (updateLocal e .tablePtr table) 13
    rw [hb.index_eq, Nat.add_comm]
    exact exec_setLocal_localAdd (hRoom hfE) hET hEB (by rw [Nat.add_comm, ← hb.index_eq]; exact hTable)
  have hfF := hAdd hfE .tablePtr table (by simp [prepareWrites])
  have hfPr := (((writeProduct_frame (hRoom hfD).1 Local.tablePtr (p.capacity*bag) 0).keepsLocal (hRoom hfD).1 (v := .vertexCount) (by decide)).trans
    ((hfD'.keepsLocal (hRoom hfC).1 (v := .vertexCount) (by decide)).trans hCCount))
  have hFCount : localVal f .vertexCount = vs.length := (localVal_update_ne (hRoom hfE).1 (by decide)).trans hfPr
  have hfRank : localVal f .rankBase = p.rank := (hfF.scratchLocal hr.1 hRb (by decide)).trans hp.rank
  have hf24 : f 24 = m 24 := hW24 hfF
  have hFrb : f 24+64 ≤ p.rank := by rw [hf24]; exact hRb
  obtain ⟨out, tf, htf, heG, hgRanks, _, hfG⟩ := exec_fillLocalArray .scan .rankBase (getLocal .vertexCount)
    vs.length p.rank 0 (hRoom hfF) (by decide) hfRank hFrb hRend (Nat.zero_le _) (by decide) (fun u h => by
      have hc := (h.scratchLocal (hRoom hfF).1 hFrb (v := .vertexCount) (by decide)).trans hFCount
      have hx := h 24 (by have := (hRoom hfF).1; rintro (⟨w, _, he⟩ | ⟨he, _⟩) <;> omega)
      have hroom : SpillRoom B u := by unfold SpillRoom; rw [hx]; exact hRoom hfF
      exact ⟨getLocal_bounds hroom (hc.trans_le hSize), hc⟩)
  have he := heA.seq (heB.seq (heC.seq (heD.seq (heE.seq (heF.seq (heG.seq HeapExec.nop))))))
  have stable (v : Local) (hV : v ∉ [.productFuel, .tablePtr]) (hD : v ∉ powerWrites .stateCount)
      (hF : v ≠ .tablePtr) (hG : v ∉ [.scan]) : localVal out v = localVal c v :=
    (hfG.scratchLocal (hRoom hfF).1 hFrb hG).trans ((localVal_update_ne (hRoom hfE).1 hF).trans
      (((writeProduct_frame (hRoom hfD).1 Local.tablePtr (p.capacity*bag) 0).keepsLocal (hRoom hfD).1 hV).trans
        (hfD'.keepsLocal (hRoom hfC).1 hD)))
  have hfG' : Frame f out (scratchWrites (f 24) [.scan] p.rank vs.length) := hfG
  rw [hf24] at hfG'
  have hf : Frame m out W := hfF.trans (hfG'.mono (by
    rintro i (⟨v, hv, hh⟩ | hh)
    · simp only [List.mem_singleton] at hv; subst v; exact Or.inl ⟨.scan, by decide, hh⟩
    · exact Or.inr hh))
  refine ⟨out, _, ?_, he, ⟨(stable .bagPtr (by decide) (by decide) (by decide) (by decide)).trans hCPtr,
    (hfG.scratchLocal (hRoom hfF).1 hFrb (by decide)).trans hFCount, ?_, ?_, hgRanks⟩, hf⟩
  · change td ≤ vs.length*(29*m 19+60)+4+16 at htd
    change tf ≤ vs.length*(9+25)+9+6 at htf
    change 11+(9+(10+(td+(te+(13+(tf+0)))))) ≤ _
    rw [Nat.mul_add] at htd ⊢
    omega
  · rw [he.preservesRegisters 19 (by decide)]
    exact (hfG.scratchLocal (hRoom hfF).1 hFrb (by decide)).trans
      ((localVal_update_ne (hRoom hfE).1 (by decide)).trans
        (((writeProduct_frame (hRoom hfD).1 Local.tablePtr (p.capacity*bag) 0).keepsLocal (hRoom hfD).1 (by decide)).trans hDState))
  · exact (hfG.scratchLocal (hRoom hfF).1 hFrb (by decide)).trans (localVal_update_self (hRoom hfE).1)
private theorem exec_setLocal_bit {B : ℕ} {m : ℕ → ℕ} {dest : Local} (hr : SpillRoom B m) {x : ℕ}
    (hx : x ≤ B) : HeapExec B (setLocal dest (.lit x)) m (updateLocal m dest x) 5 :=
  exec_setLocal_at hr hx (by change (27 : ℕ) ≤ 64; decide) rfl

private theorem exec_setIndex_local {B : ℕ} {m : ℕ → ℕ} {r v : Local} {e : AddrExpr} {base idx x : ℕ}
    (hr : SpillRoom B m) (hb : localVal m r = base) (hi : localVal m v = idx)
    (hlo : 64 ≤ base+idx) (hB : base+idx ≤ B) (he : e.bounds m B) (hd : 26+e.depth ≤ 64)
    (hx : e.eval m = x) :
    HeapExec B (setIndex (getLocal r) (getLocal v) e) m (Function.update m (base+idx) x) (10 + (e.compile 26).length) := by
  let a := getLocal r .+. getLocal v
  have hA : a.eval m = base+idx := by change localVal m r + localVal m v = _; rw [hb, hi]
  have hBounds : a.bounds m B := by
    refine ⟨getLocal_bounds hr (hb.trans_le (by omega)), getLocal_bounds hr (hi.trans_le (by omega)), ?_⟩
    change a.eval m ≤ B; rwa [hA]
  have h := HeapExec.put ⟨hBounds, by change (28 : ℕ) ≤ 64; decide⟩ ⟨he,hd⟩ (hA.symm ▸ hlo)
  rw [hA,hx] at h
  have hcost : (heapStore a e).len = 10+(e.compile 26).length := by
    simp only [heapStore, linearCode_len, List.length_append]
    change 9+(e.compile 26).length+1 = _; omega
  rwa [hcost] at h

set_option maxHeartbeats 900000 in
private theorem exec_setLocal_indexSucc {B : ℕ} {m : ℕ → ℕ} {dest r v : Local} {base idx x : ℕ}
    (hr : SpillRoom B m) (hb : localVal m r = base) (hi : localVal m v = idx)
    (hlo : 64 ≤ base+idx) (hB : base+idx ≤ B) (hx : m (base+idx) = x) (hX : x+1 ≤ B) :
    HeapExec B (setLocal dest (atIndex (getLocal r) (getLocal v) .+. .lit 1)) m (updateLocal m dest (x+1)) 16 := by
  apply exec_setLocal_at hr
  · have he : (getLocal r .+. getLocal v).eval m = base+idx := by
      change localVal m r + localVal m v = _
      rw [hb, hi]
    refine ⟨⟨⟨getLocal_bounds hr (hb.trans_le (by omega)), getLocal_bounds hr (hi.trans_le (by omega)), ?_⟩, ?_, ?_⟩,
      (show 1 ≤ B by omega), ?_⟩
    · change (getLocal r .+. getLocal v).eval m ≤ B; rwa [he]
    · rwa [he]
    · rw [he, hx]; omega
    · change m ((getLocal r .+. getLocal v).eval m) + 1 ≤ B
      rwa [he, hx]
  · change (29 : ℕ) ≤ 64; decide
  · change m (localVal m r + localVal m v) + 1 = _; rw [hb, hi, hx]

private theorem Frame.scratchRoom {B : ℕ} {m out : ℕ → ℕ} {vs : List Local} {base len : ℕ}
    (hf : Frame m out (scratchWrites (m 24) vs base len)) (hr : SpillRoom B m) (hb : m 24+64 ≤ base) :
    SpillRoom B out := by
  have h := hr.1
  unfold SpillRoom
  rw [hf 24 (by rintro (⟨w, _, he⟩ | ⟨hl, _⟩) <;> omega)]
  exact hr

private theorem Frame.scratchBelow {m out : ℕ → ℕ} {vs : List Local} {base len : ℕ}
    (hf : Frame m out (scratchWrites (m 24) vs base len)) (hb : m 24 ≤ base) :
    Frame m out (fun i => m 24 ≤ i) :=
  hf.mono (by rintro i (⟨w, _, he⟩ | ⟨hl, _⟩) <;> omega)

private theorem Frame.addScratchLocal {m u : ℕ → ℕ} {vs : List Local} {base len : ℕ} {v : Local}
    (h : Frame m u (scratchWrites (m 24) vs base len)) (hr : 64 ≤ m 24) (hb : m 24 ≤ base)
    (hv : v ∈ vs) (x : ℕ) : Frame m (updateLocal u v x) (scratchWrites (m 24) vs base len) := by
  apply h.trans
  have ht := updateLocal_frame u v x
  rw [h.scratchBelow hb 24 (by omega)] at ht
  exact ht.mono (by rintro i ⟨w, hw, hi⟩; simp only [List.mem_singleton] at hw; subst w; exact Or.inl ⟨v,hv,hi⟩)

private theorem Frame.addScratchIndex {m u : ℕ → ℕ} {vs : List Local} {base len idx : ℕ}
    (h : Frame m u (scratchWrites (m 24) vs base len)) (hi : idx < len) (x : ℕ) :
    Frame m (Function.update u (base+idx) x) (scratchWrites (m 24) vs base len) :=
  h.trans (fun i hnot => Function.update_of_ne (fun he => hnot (Or.inr (by unfold onInterval; omega))) ..)

private def bumpWrites : List Local := [.pos,.changed,.rank]

private def carryThen : HeapStmt :=
  .seq (setIndex (getLocal .rankBase) (getLocal .pos) (.lit 0)) (incLocal .pos)
private def carryDone : HeapStmt :=
  .seq (setIndex (getLocal .rankBase) (getLocal .pos) (getLocal .rank)) (setLocal .changed (.lit 0))
private def carryTest : HeapStmt := .branch (.reg 19 .-. getLocal .rank) carryDone carryThen
private def carryBody : HeapStmt := .branch (getLocal .vertexCount .-. getLocal .pos)
  (heapSequence [setLocal .rank (atIndex (getLocal .rankBase) (getLocal .pos) .+. .lit 1), carryTest])
  (setLocal .changed (.lit 0))

private theorem readSlice_cons_parts {m : ℕ → ℕ} {base d : ℕ} {ds : List ℕ}
    (h : readSlice m base (d::ds)) : m base = d ∧ readSlice m (base+1) ds := by
  have h0 := h 0 (by simp)
  exact ⟨by simpa using h0, fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) (by simp; omega)⟩

private theorem readSlice_cons_join {m : ℕ → ℕ} {base d : ℕ} {ds : List ℕ}
    (hd : m base = d) (ht : readSlice m (base+1) ds) : readSlice m base (d::ds) := by
  intro j hj
  cases j with
  | zero => simpa using hd
  | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using ht j (by simp at hj; omega)

set_option maxHeartbeats 1800000 in
private theorem exec_carryLoop {B a base : ℕ} (ds : List ℕ) (p : ℕ) (m : ℕ → ℕ)
    (hr : SpillRoom B m) (hb : m 24+64 ≤ base) (hend : base+p+ds.length ≤ B)
    (ha : 0 < a) (hAB : a ≤ B) (hA : m 19 = a) (hBase : localVal m .rankBase = base)
    (hc : localVal m .vertexCount = p+ds.length) (hp : localVal m .pos = p)
    (hchg : localVal m .changed = 1) (hd : readSlice m (base+p) ds) (hds : ∀ x ∈ ds, x < a) :
    ∃ out t, t ≤ 70*ds.length+30 ∧ HeapExec B (.loop (getLocal .changed) carryBody) m out t ∧
      localVal out .changed = 0 ∧ readSlice out (base+p) (nextDigits a ds) ∧
      Frame m out (scratchWrites (m 24) bumpWrites (base+p) ds.length) := by
  induction ds generalizing p m with
  | nil =>
    have hB : 1 ≤ B := ha.trans_le hAB
    let out := updateLocal m .changed 0
    have he := exec_setLocal_bit (dest := .changed) hr (Nat.zero_le B)
    have hcond : TestAllowed B m (getLocal .vertexCount .-. getLocal .pos) :=
      ⟨⟨getLocal_bounds hr (hc.trans_le (by simp at *; omega)), getLocal_bounds hr (hp.trans_le (by simp at *; omega))⟩, by decide⟩
    have hzero : (getLocal .vertexCount .-. getLocal .pos).eval m = 0 := by change localVal m .vertexCount-localVal m .pos = 0; simp [hc,hp]
    have hvO : localVal out .changed = 0 := localVal_update_self hr.1
    have hstop : TestAllowed B out (getLocal .changed) := ⟨getLocal_bounds (hr.update .changed 0) (hvO.trans_le (Nat.zero_le _)), by decide⟩
    have hx := HeapExec.loop_step (e := getLocal .changed) (body := carryBody)
      ⟨getLocal_bounds hr (hchg.trans_le hB), by decide⟩ (by simp [hchg])
      (.branch_false hcond hzero he) (.loop_exit hstop hvO)
    refine ⟨out, _, (by decide), hx, hvO, ?_, ?_⟩
    · intro j hj; simp [nextDigits] at hj
    · apply (updateLocal_frame m .changed 0).mono
      rintro i ⟨v, hv, he⟩
      simp only [List.mem_singleton] at hv
      subst v
      exact Or.inl ⟨.changed, by decide, he⟩
  | cons d ds ih =>
    let W := scratchWrites (m 24) bumpWrites (base+p) (d::ds).length
    have hd' := readSlice_cons_parts hd
    have hdb : d+1 ≤ a := by have := hds d (by simp); omega
    have hdTail : ∀ x ∈ ds, x < a := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    have hb0 : m 24 ≤ base+p := by omega
    have hb64 : m 24+64 ≤ base+p := by omega
    have hlen : p+ds.length+1 ≤ B := by simp at hend; omega
    have hPosB : p ≤ B := by omega
    have hB : 1 ≤ B := ha.trans_le hAB
    have hPush {s} (h : Frame m s W) (v : Local) (x : ℕ) (hv : v ∈ bumpWrites) : Frame m (updateLocal s v x) W :=
      h.addScratchLocal hr.1 hb0 hv x
    have hRoom {s} (h : Frame m s W) : SpillRoom B s := h.scratchRoom hr hb64
    have h24 {s} (h : Frame m s W) : s 24 = m 24 := h.scratchBelow hb0 24 (by have := hr.1; omega)
    have hGuard : TestAllowed B m (getLocal .changed) := ⟨getLocal_bounds hr (hchg.trans_le hB), by decide⟩
    have hCond : TestAllowed B m (getLocal .vertexCount .-. getLocal .pos) :=
      ⟨⟨getLocal_bounds hr (hc.trans_le (by simpa only [List.length_cons, Nat.add_assoc] using hlen)),
        getLocal_bounds hr (hp.trans_le hPosB)⟩, by decide⟩
    have hNonempty : (getLocal .vertexCount .-. getLocal .pos).eval m ≠ 0 := by
      change localVal m .vertexCount-localVal m .pos ≠ 0; simp [hc,hp]
    let s := updateLocal m .rank (d+1)
    have hS : HeapExec B (setLocal .rank (atIndex (getLocal .rankBase) (getLocal .pos) .+. .lit 1)) m s 16 :=
      exec_setLocal_indexSucc hr hBase hp (by have := hr.1; omega) (by omega) hd'.1 (hdb.trans hAB)
    have hfS := hPush (Frame.refl m W) .rank (d+1) (by decide)
    have hS19 : s 19 = a := (hS.preservesRegisters 19 (by decide)).trans hA
    have hSPos : localVal s .pos = p := (localVal_update_ne hr.1 (by decide)).trans hp
    have hSBase : localVal s .rankBase = base := (localVal_update_ne hr.1 (by decide)).trans hBase
    have hSRank : localVal s .rank = d+1 := localVal_update_self hr.1
    have hCnd : TestAllowed B s (.reg 19 .-. getLocal .rank) :=
      ⟨⟨⟨by decide, hS19.trans_le hAB⟩,getLocal_bounds (hRoom hfS) (hSRank.trans_le (hdb.trans hAB))⟩,by decide⟩
    have hCndVal : (AddrExpr.reg 19 .-. getLocal .rank).eval s = a-(d+1) := by
      change s 19-localVal s .rank = _; rw [hS19,hSRank]
    have hSAdd : 64 ≤ base+p := by have := hr.1; omega
    have hSBound : base+p ≤ B := by omega
    have hTail {u} (h : Frame m u (localsWritten (m 24) bumpWrites)) : readSlice u (base+p+1) ds := by
      intro j hj
      rw [h _ (by rintro ⟨w, _, he⟩; have := local_ctorIdx_lt w; omega)]
      exact hd'.2 j hj
    by_cases hcarry : d+1 < a
    · let mid := Function.update s (base+p) (d+1)
      have heM : HeapExec B (setIndex (getLocal .rankBase) (getLocal .pos) (getLocal .rank)) s mid 14 :=
        exec_setIndex_local (hRoom hfS) hSBase hSPos hSAdd hSBound (getLocal_bounds (hRoom hfS) (hSRank.trans_le (hdb.trans hAB)))
          (by decide) hSRank
      have hfM : Frame m mid W := hfS.addScratchIndex (idx := 0) (by simp) (d+1)
      let out := updateLocal mid .changed 0
      have heO := exec_setLocal_bit (dest := .changed) (hRoom hfM) (Nat.zero_le B)
      have hfO := hPush hfM .changed 0 (by decide)
      have hOCh : localVal out .changed = 0 := localVal_update_self (hRoom hfM).1
      have hExit : TestAllowed B out (getLocal .changed) := ⟨getLocal_bounds (hRoom hfO) (hOCh.trans_le (Nat.zero_le _)), by decide⟩
      have heSub := HeapExec.branch_true (yes := carryDone) (no := carryThen) hCnd (hCndVal.trans_ne (by omega)) (heM.seq heO)
      have heBody : HeapExec B carryBody m out _ := .branch_true hCond hNonempty (hS.seq (heSub.seq HeapExec.nop))
      have he := HeapExec.loop_step hGuard (show (getLocal .changed).eval m ≠ 0 from by simp [hchg]) heBody (.loop_exit hExit hOCh)
      refine ⟨out, _, ?_, he, hOCh, ?_, hfO⟩
      · change 65 ≤ 70*(d::ds).length+30; simp; omega
      rw [nextDigits, if_pos hcarry]
      apply readSlice_cons_join
      · change updateLocal mid .changed 0 (base+p) = d+1
        rw [updateLocal_apply_of_ne (by have := h24 hfM; have := local_ctorIdx_lt Local.changed; omega)]
        exact Function.update_self ..
      · intro j hj
        change updateLocal mid .changed 0 (base+p+1+j) = _
        rw [updateLocal_apply_of_ne (by have := h24 hfM; have := local_ctorIdx_lt Local.changed; omega)]
        rw [show mid (base+p+1+j) = s (base+p+1+j) from Function.update_of_ne (by omega) ..]
        exact hTail (by exact (updateLocal_frame m .rank (d+1)).mono (by simp [localsWritten,bumpWrites])) j hj
    · let mid := Function.update s (base+p) 0
      have heM : HeapExec B (setIndex (getLocal .rankBase) (getLocal .pos) (.lit 0)) s mid 11 :=
        exec_setIndex_local (hRoom hfS) hSBase hSPos hSAdd hSBound (Nat.zero_le B) (by decide) rfl
      have hfM : Frame m mid W := hfS.addScratchIndex (idx := 0) (by simp) 0
      have localM (v : Local) : localVal mid v = localVal s v := by
        unfold localVal
        rw [h24 hfM, ← h24 hfS]
        exact Function.update_of_ne (by have := h24 hfS; have := local_ctorIdx_lt v; omega) ..
      have hMPos := (localM .pos).trans hSPos
      have heN := incLocal_exec (v := .pos) (hRoom hfM) (by rw [hMPos]; omega)
      rw [hMPos] at heN
      let n := updateLocal mid .pos (p+1)
      have hfN := hPush hfM .pos (p+1) (by decide)
      have hNPos : localVal n .pos = p+1 := localVal_update_self (hRoom hfM).1
      have hNCh : localVal n .changed = 1 :=
        (localVal_update_ne (hRoom hfM).1 (by decide)).trans ((localM .changed).trans ((localVal_update_ne hr.1 (by decide)).trans hchg))
      have hNBase := (hfN.scratchLocal hr.1 hb64 (v := .rankBase) (by decide)).trans hBase
      have hNCount := (hfN.scratchLocal hr.1 hb64 (v := .vertexCount) (by decide)).trans hc
      have heSub := HeapExec.branch_false (yes := carryDone) (no := carryThen) hCnd (hCndVal.trans (by omega)) (heM.seq heN)
      have heBody : HeapExec B carryBody m n _ := .branch_true hCond hNonempty (hS.seq (heSub.seq HeapExec.nop))
      have hN19 := (heBody.preservesRegisters 19 (by decide)).trans hA
      have hNd : readSlice n (base+(p+1)) ds := by
        intro j hj
        have hej : base+(p+1)+j = base+p+1+j := by omega
        rw [hej]
        change updateLocal mid .pos (p+1) (base+p+1+j) = _
        rw [updateLocal_apply_of_ne (by have := h24 hfM; have := local_ctorIdx_lt Local.pos; omega)]
        rw [show mid (base+p+1+j) = s (base+p+1+j) from Function.update_of_ne (by omega) ..]
        exact hTail ((updateLocal_frame m .rank (d+1)).mono (by simp [localsWritten,bumpWrites])) j hj
      have hn24 : n 24 = m 24 := h24 hfN
      obtain ⟨out, t, ht, heT, hOCh, hOD, hfO⟩ := ih (p+1) n (hRoom hfN) (by rwa [hn24])
        (by simp only [List.length_cons] at hend; omega) hN19 hNBase (by change localVal n .vertexCount = p+1+ds.length; rw [hNCount]; simp; omega) hNPos hNCh hNd hdTail
      have he := HeapExec.loop_step hGuard (show (getLocal .changed).eval m ≠ 0 from by simp [hchg]) heBody heT
      have hf : Frame m out W := hfN.trans (hfO.mono (by
        rintro i (⟨v, hv, he⟩ | ⟨hl, hh⟩)
        · exact Or.inl ⟨v,hv,he.trans (congrArg (· + v.ctorIdx) hn24)⟩
        · exact Or.inr ⟨by omega, by simp; omega⟩))
      refine ⟨out, _, ?_, he, hOCh, ?_, hf⟩
      · change 61+t ≤ _; simp; omega
      rw [nextDigits, if_neg hcarry]
      apply readSlice_cons_join ?_ (by simpa only [Nat.add_assoc] using hOD)
      rw [hfO _ (by
        rintro (⟨v, _, hh⟩ | ⟨hh, _⟩)
        · have := local_ctorIdx_lt v; omega
        · omega)]
      change updateLocal mid .pos (p+1) (base+p) = 0
      rw [updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.pos; have := h24 hfM; omega)]
      exact Function.update_self ..

private theorem exec_bumpRanks {B a base : ℕ} (ds : List ℕ) (m : ℕ → ℕ)
    (hr : SpillRoom B m) (hb : m 24+64 ≤ base) (hend : base+ds.length ≤ B)
    (ha : 0 < a) (hAB : a ≤ B) (hA : m 19 = a) (hBase : localVal m .rankBase = base)
    (hc : localVal m .vertexCount = ds.length)
    (hd : readSlice m base ds) (hds : ∀ x ∈ ds, x < a) :
    ∃ out t, t ≤ 70*ds.length+40 ∧ HeapExec B bumpRanks m out t ∧
      readSlice out base (nextDigits a ds) ∧ Frame m out (scratchWrites (m 24) bumpWrites base ds.length) := by
  let W := scratchWrites (m 24) bumpWrites base ds.length
  let s := updateLocal m .pos 0
  let u := updateLocal s .changed 1
  have hs := exec_setLocal_bit (dest := .pos) hr (Nat.zero_le _)
  have ht := exec_setLocal_bit (dest := .changed) (hr.update .pos 0) (ha.trans_le hAB)
  have hfs : Frame m s W := (Frame.refl m W).addScratchLocal hr.1 (by omega) (by decide) 0
  have hfu : Frame m u W := hfs.addScratchLocal hr.1 (by omega) (by decide) 1
  have hu24 := hfu.scratchBelow (by omega) 24 (by have := hr.1; omega)
  have hu19 := (hs.seq ht).preservesRegisters 19 (by decide)
  have hs24 : s 24 = m 24 := updateLocal_base hr.1
  have hh : readSlice u base ds := by
    intro j hj
    change updateLocal s .changed 1 (base+j) = _
    rw [updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.changed; omega)]
    change updateLocal m .pos 0 (base+j) = _
    rw [updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.pos; omega)]
    exact hd j hj
  obtain ⟨out, t, ht', he, _, hnew, hf⟩ := exec_carryLoop ds 0 u (hfu.scratchRoom hr hb) (by rwa [hu24])
    (by simpa) ha hAB (hu19.trans hA) ((hfu.scratchLocal hr.1 hb (by decide)).trans hBase)
    (Nat.zero_add _ ▸ ((hfu.scratchLocal hr.1 hb (by decide)).trans hc))
    ((localVal_update_ne (hr.update .pos 0).1 (by decide)).trans (localVal_update_self hr.1))
    (localVal_update_self (hr.update .pos 0).1) (by simpa only [Nat.add_zero] using hh) hds
  rw [hu24, Nat.add_zero] at hf
  exact ⟨out, 5+(5+(t+0)), by omega, hs.seq (ht.seq (he.seq HeapExec.nop)), by simpa only [Nat.add_zero] using hnew,
    hfu.trans hf⟩
private def programBound {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) : ℕ :=
  dpSpaceLimit (instanceWords G L D) (dpMachine.len+64)

private def layoutPlan {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) : ArrayPlan :=
  ⟨64 + (instanceWords G L D).length + n + D.count, n, D.count,
    (rowMax 1 (inputRows L))^(maxBag D.bag)⟩

private theorem layoutPlan_stop {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) :
    (layoutPlan G L D).stop ≤ programBound G L D := by
  let x := instanceWords G L D
  let a := rowMax 1 (inputRows L)
  let d := maxBag D.bag
  have hnb := graphSize_le_input G L D
  change n+D.count ≤ x.length at hnb
  have hlen := inputLength_le x
  have ha : a ≤ inputCost x + 1 := by
    apply rowMax_le (by omega)
    intro row hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    simp only [List.length_map, Finset.length_sort]
    have hr : (listCode L).length ≤ x.length := by simp [x, instanceWords]; omega
    exact (list_card_le_codeLength L v).trans (hr.trans (hlen.trans (Nat.le_succ _)))
  have hd : d ≤ n := by
    have hfold (xs : List (Fin D.count)) (q : ℕ) (hq : q ≤ n) :
        xs.foldl (fun cur v => max cur (D.bag v).card) q ≤ n := by
      induction xs generalizing q with
      | nil => exact hq
      | cons v xs ih => exact ih _ (max_le hq (by simpa using Finset.card_le_univ (D.bag v)))
    exact hfold _ _ (Nat.zero_le _)
  have hb := dpSpaceLimit_arrays x (dpMachine.len+63) D.count n a d (by omega) (by omega) ha hd
  have hcap : 0 < a^d := pow_pos (lt_of_lt_of_le (by decide) (rowMax_initial_le ..)) _
  have h1 : programBound G L D = 2 * dpSpaceLimit x (dpMachine.len+63) := by
    unfold programBound dpSpaceLimit
    have he : (inputCost x+1)^2 + 16*(inputCost x+1) + (dpMachine.len+64)+128 =
      1+((inputCost x+1)^2+16*(inputCost x+1)+(dpMachine.len+63)+128) := by omega
    change 2^((inputCost x+1)^2+16*(inputCost x+1)+(dpMachine.len+64)+128) = _
    rw [he,pow_add]; rfl
  rw [h1]
  change 64 + x.length+n+D.count+64+D.count+(a^d)*D.count+a^d+n+n+n ≤ _
  rw [Nat.add_mul] at hb
  rw [Nat.mul_comm D.count (a^d)] at hb
  omega

private theorem layoutPlan_from_decoded {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m : ℕ → ℕ} (h : DecodedLayout G L D m) :
    m 24 = (layoutPlan G L D).heap ∧ m 16 = (layoutPlan G L D).vertices ∧
    m 20 = (layoutPlan G L D).bags ∧ (layoutPlan G L D).capacity = m 19 ^ m 23 := by
  refine ⟨?_, h.nReg, h.bReg, ?_⟩
  · rw [h.heap,h.bagsBase,h.allowedBase]; rfl
  · rw [h.radix,(decoded_bounds h).2.2.2.2.1]; rfl

private theorem layoutPlan_cost {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n) :
    dpSteps G L D = (inputCost (instanceWords G L D)+1)^8 * (layoutPlan G L D).capacity := rfl
private theorem readSlice_of_frame {m out : ℕ → ℕ} {base cap : ℕ} {ws : List ℕ}
    (h : readSlice m base ws) (hf : Frame m out (fun i => cap ≤ i)) (hEnd : base+ws.length ≤ cap) :
    readSlice out base ws := fun i hi => (hf _ (by omega)).trans (h i hi)

private theorem readSlice_split {m : ℕ → ℕ} {base : ℕ} {pre body post : List ℕ}
    (h : readSlice m base (pre ++ body ++ post)) : readSlice m (base+pre.length) body := by
  rw [List.append_assoc] at h
  exact readSlice_append_left (readSlice_append_right h)

private theorem row_at_inside {m : ℕ → ℕ} {src : ℕ} {rows : List (List ℕ)}
    (h : readSlice m src (rowCode rows)) (i : Fin rows.length) :
    let ptr := (rowPointers src rows).getD i.val 0
    src ≤ ptr ∧ ptr+1+rows[i.val].length ≤ src+(rowCode rows).length ∧
      m ptr = rows[i.val].length ∧ readSlice m (ptr+1) rows[i.val] := by
  have hh := row_at h i
  dsimp only
  rw [rowPointers_get rows i.isLt] at hh ⊢
  have hrows : rows = rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) := by
    have hh' := (List.take_append_getElem i.isLt ▸ List.take_append_drop (i.val+1) rows).symm
    simpa only [List.append_assoc, List.singleton_append] using hh'
  have hlen : (rowCode rows).length = (rowCode (rows.take i.val)).length+1+rows[i.val].length+
      (rowCode (rows.drop (i.val+1))).length := by
    conv_lhs => rw [hrows]
    simp only [rowCode_append, rowCode_cons, List.length_append, List.length_cons]; omega
  exact ⟨by omega, by omega, hh.1, hh.2⟩

private def verticesOf {n : ℕ} (V : Finset (Fin n)) : List ℕ := (V.sort (· ≤ ·)).map Fin.val
private def colorsOf {k : ℕ} (V : Finset (Fin k)) : List ℕ := (V.sort (· ≤ ·)).map Fin.val

private theorem get_bagRows {n : ℕ} (D : TreeData n) (i : Fin D.count) :
    (bagRows D).getD i.val [] = verticesOf (D.bag i) := by
  simp [bagRows, verticesOf, List.getD_eq_getElem, i.isLt]

private theorem get_inputRows {n k : ℕ} (L : Fin n → Finset (Fin k)) (i : Fin n) :
    (inputRows L).getD i.val [] = colorsOf (L i) := by
  simp [inputRows, colorsOf, List.getD_eq_getElem, i.isLt]

private theorem decodedWords_end {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m : ℕ → ℕ} (h : DecodedLayout G L D m) :
    64+(instanceWords G L D).length ≤ m 24 := by
  rw [h.heap,h.bagsBase,h.allowedBase]; omega

private theorem decoded_bag_header {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m out : ℕ → ℕ} (h : DecodedLayout G L D m) (i : Fin D.count)
    (hf : Frame m out (fun j => m 24 ≤ j)) (hbag : localVal out .bag = i.val) :
    ∃ ptr, BagHeader (layoutPlan G L D) out i.val
      ((layoutPlan G L D).table+(layoutPlan G L D).capacity*i.val) ptr (verticesOf (D.bag i)) := by
  have hbase : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have iLen : i.val < (bagRows D).length := by simpa [bagRows] using i.isLt
  have hrows : readSlice m (bagStart G L D) (rowCode (bagRows D)) := by
    have hw := h.words
    rw [instanceWords_chunks] at hw
    have hs := readSlice_append_right hw
    rw [show 64 + (((graphCode G ++ [k]) ++ rowCode (inputRows L)) ++ graphCode D.tree).length = bagStart G L D from by
      simp only [List.length_append, List.length_singleton, graphCode_length, bagStart, treeStart, listStart]; omega] at hs
    exact hs
  let ptr := (rowPointers (bagStart G L D) (bagRows D)).getD i.val 0
  have hdata := row_at_inside hrows ⟨i.val,iLen⟩
  change bagStart G L D ≤ ptr ∧ ptr+1+(bagRows D)[i.val].length ≤ _ ∧
    m ptr = (bagRows D)[i.val].length ∧ readSlice m (ptr+1) (bagRows D)[i.val] at hdata
  have hrow := get_bagRows D i
  rw [List.getD_eq_getElem _ _ iLen] at hrow
  rw [hrow] at hdata
  obtain ⟨hptrLo, hptrHi, hcount, hrowData⟩ := hdata
  have hptrLo' : 64 ≤ ptr := by unfold bagStart treeStart listStart at hptrLo; omega
  have hptrHi' : ptr+1+(verticesOf (D.bag i)).length ≤ m 24 :=
    hptrHi.trans ((instanceWords_length G L D).symm.trans_le (decodedWords_end h))
  have h22 : out 22 = m 22 := hf 22 (by omega)
  have h19 : out 19 = m 19 := hf 19 (by omega)
  have h23 : out 23 = m 23 := hf 23 (by omega)
  have h24 : out 24 = m 24 := by
    -- Heap execution preserves the decoded registers. The heap boundary is at least 64.
    exact hf 24 (by omega)
  have hlookupHi : m 22+i.val < m 24 := by have := i.isLt; rw [h.heap]; omega
  have hlookup : m (m 22+i.val) = ptr := by
    apply h.bagPointers
    simpa [rowPointers_length] using iLen
  have hLayout := layoutPlan_from_decoded h
  have hcap := hLayout.2.2.2
  have db := decoded_bounds h
  refine ⟨ptr, ⟨hbag, i.isLt, ?_, ?_, ?_, hptrLo', hptrHi'.trans_eq hLayout.1,
    (hf ptr (by omega)).trans hcount, readSlice_of_frame hrowData hf hptrHi', ?_, ?_, ?_, ?_, rfl⟩⟩
  · rw [h22, hf _ (by omega)]; exact hlookup
  · rw [h22,h.bagsBase,h.allowedBase]; omega
  · rw [h22,← hLayout.1]; exact hlookupHi
  · simpa [verticesOf, layoutPlan] using Finset.card_le_univ (D.bag i)
  · simpa [verticesOf,h23,db.2.2.2.2.1] using le_maxBag D.bag i
  · rw [h19]; exact db.1
  · rw [h19,h23]; exact hcap

private theorem decoded_word_bound {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m out : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m out (fun j => m 24 ≤ j)) (j : ℕ) (hLo : 64 ≤ j)
    (hHi : j < 64+(instanceWords G L D).length) : out j ≤ programBound G L D := by
  have haddr : 64 + (j-64) = j := by omega
  have hw := (h.words (j-64) (by omega))
  rw [haddr] at hw
  rw [hf j (by have := decodedWords_end h; omega),hw]
  exact (inputWord_le (by omega)).trans ((le_max_right _ _).trans (dpSpaceLimit_base ..))
private theorem valuesOf_get {n : ℕ} (V : Finset (Fin n)) (i : Fin V.card) :
    (verticesOf V).getD i.val 0 = (V.orderIsoOfFin rfl i).val.val := by
  have hi : i.val < (verticesOf V).length := by simpa [verticesOf] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [verticesOf, List.getElem_map, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
  rfl

private theorem decoded_colors {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m out : ℕ → ℕ} (h : DecodedLayout G L D m) (i : Fin n)
    (hf : Frame m out (fun j => m 24 ≤ j)) :
    ∃ ptr, 64 ≤ out 18+i.val ∧ out 18+i.val < out 24 ∧ out (out 18+i.val) = ptr ∧
      64 ≤ ptr ∧ ptr+1+(colorsOf (L i)).length ≤ out 24 ∧ out ptr = (colorsOf (L i)).length ∧
      readSlice out (ptr+1) (colorsOf (L i)) ∧
      (∀ j < (colorsOf (L i)).length, (colorsOf (L i)).getD j 0 ≤ programBound G L D) := by
  have hbase : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have iLen : i.val < (inputRows L).length := by simpa [inputRows] using i.isLt
  have hrows : readSlice m (listStart G) (rowCode (inputRows L)) := by
    have hw := h.words
    rw [instanceWords_chunks] at hw
    simp only [List.append_assoc] at hw
    have rr := readSlice_split (pre := graphCode G ++ [k]) (body := rowCode (inputRows L))
      (post := graphCode D.tree ++ rowCode (bagRows D)) (by simpa only [List.append_assoc] using hw)
    convert rr using 2
    simp only [List.length_append, List.length_singleton, graphCode_length, listStart]; omega
  let ptr := (rowPointers (listStart G) (inputRows L)).getD i.val 0
  have hdata := row_at_inside hrows ⟨i.val,iLen⟩
  change listStart G ≤ ptr ∧ ptr+1+(inputRows L)[i.val].length ≤ _ ∧
    m ptr = (inputRows L)[i.val].length ∧ readSlice m (ptr+1) (inputRows L)[i.val] at hdata
  have hrow := get_inputRows L i
  rw [List.getD_eq_getElem _ _ iLen] at hrow
  rw [hrow] at hdata
  obtain ⟨hptrLo, hptrHi, hcount, hrowData⟩ := hdata
  have hLow : 64 ≤ ptr := by unfold listStart at hptrLo; omega
  have hEnd := instanceWords_length G L D
  have hptrHi' : ptr+1+(colorsOf (L i)).length ≤ 64+(instanceWords G L D).length := by
    unfold bagStart treeStart at hEnd
    omega
  have hptrHeap := hptrHi'.trans (decodedWords_end h)
  have h18 : out 18 = m 18 := hf 18 (by omega)
  have h24 : out 24 = m 24 := hf 24 (by omega)
  have hidx : m 18+i.val < m 24 := by rw [h.heap,h.bagsBase]; have := i.isLt; omega
  have hlook : m (m 18+i.val) = ptr := h.allowedPointers _ (by simpa [rowPointers_length] using iLen)
  have hrowOut := readSlice_of_frame hrowData hf hptrHeap
  refine ⟨ptr, ?_, ?_, ?_, hLow, ?_, (hf ptr (by omega)).trans hcount, hrowOut, ?_⟩
  · rw [h18,h.allowedBase]; omega
  · rwa [h18,h24]
  · rw [h18,hf _ (by omega)]; exact hlook
  · rwa [h24]
  · intro j hj
    rw [← hrowOut j hj]
    exact decoded_word_bound h hf _ (by omega) (by omega)

private theorem decoded_graph_bit {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m out : ℕ → ℕ} (h : DecodedLayout G L D m) (u v : Fin n)
    (hf : Frame m out (fun j => m 24 ≤ j)) :
    out (65+n*u.val+v.val) = if G.graph.Adj u v then 1 else 0 := by
  have hbase : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hgraph : readSlice m 65 (graphMatrix G) := by
    have he : instanceWords G L D = n :: (graphMatrix G ++ (listCode L ++ D.code)) := by
      simp [instanceWords, graphCode, graphMatrix, List.append_assoc]
    have hh := h.words
    rw [he] at hh
    change readSlice m 64 ([n] ++ (graphMatrix G ++ (listCode L ++ D.code))) at hh
    exact readSlice_append_left (readSlice_append_right hh)
  have hroom : 65+n*n ≤ m 24 := by
    have hh := decodedWords_end h
    have he := graphCode_length G
    unfold instanceWords at hh
    simp only [List.length_append] at hh
    omega
  have hgo : readSlice out 65 (graphMatrix G) := readSlice_of_frame hgraph hf (by rwa [graphMatrix_length])
  rw [Nat.mul_comm]; exact matrix_at G hgo u v
private theorem localIndex_bounds {B : ℕ} {m : ℕ → ℕ} {r v : Local} {base idx x : ℕ}
    (hr : SpillRoom B m) (hb : localVal m r = base) (hi : localVal m v = idx)
    (hlo : 64 ≤ base+idx) (hB : base+idx ≤ B) (hx : m (base+idx) = x) (hX : x ≤ B) :
    (atIndex (getLocal r) (getLocal v)).bounds m B ∧
      (atIndex (getLocal r) (getLocal v)).eval m = x := by
  have he : (getLocal r .+. getLocal v).eval m = base+idx := by
    change localVal m r+localVal m v = _; rw [hb, hi]
  refine ⟨⟨⟨getLocal_bounds hr (hb.trans_le (by omega)), getLocal_bounds hr (hi.trans_le (by omega)), ?_⟩,
      ?_, ?_⟩, ?_⟩
  · change (getLocal r .+. getLocal v).eval m ≤ B; rwa [he]
  · rwa [he]
  · rw [he, hx]; exact hX
  · change m ((getLocal r .+. getLocal v).eval m) = x; rw [he, hx]

private theorem exec_setLocal_localIndex {B : ℕ} {m : ℕ → ℕ} {dest r v : Local} {base idx x : ℕ}
    (hr : SpillRoom B m) (hb : localVal m r = base) (hi : localVal m v = idx)
    (hlo : 64 ≤ base+idx) (hB : base+idx ≤ B) (hx : m (base+idx) = x) (hX : x ≤ B) :
    HeapExec B (setLocal dest (atIndex (getLocal r) (getLocal v))) m (updateLocal m dest x) 14 := by
  have h := localIndex_bounds hr hb hi hlo hB hx hX
  exact exec_setLocal_at hr h.1 (by change (29 : ℕ) ≤ 64; decide) h.2

private def rankColorWrites : List Local := [.valid,.pos,.vertex,.valuePtr,.rank]

private structure RankColorInput (m : ℕ → ℕ) (B count bagPtr ranks colors : ℕ)
    (vertex digit : ℕ → ℕ) (lists : ℕ → List ℕ) : Prop where
  room : SpillRoom B m
  countReg : localVal m .vertexCount = count
  bagReg : localVal m .bagPtr = bagPtr
  rankBase : localVal m .rankBase = ranks
  colorBase : localVal m .colorBase = colors
  colorsLo : m 24+64 ≤ colors
  colorsHi : colors+count ≤ B
  ranksLo : m 24+64 ≤ ranks
  ranksHi : ranks+count ≤ colors
  bagLo : 64 ≤ bagPtr
  bagHi : bagPtr+count ≤ m 24
  bagData : ∀ j < count, m (bagPtr+j) = vertex j ∧ vertex j ≤ B
  rankData : ∀ j < count, m (ranks+j) = digit j ∧ digit j ≤ B
  allowed : ∀ j < count, ∃ p, 64 ≤ m 18+vertex j ∧ m 18+vertex j < m 24 ∧
      m (m 18+vertex j) = p ∧ 64 ≤ p ∧ p+1+(lists j).length ≤ m 24 ∧ m p = (lists j).length ∧
      readSlice m (p+1) (lists j) ∧ (∀ k < (lists j).length, (lists j).getD k 0 ≤ B)

private def ranksFit (count : ℕ) (digit : ℕ → ℕ) (lists : ℕ → List ℕ) : Prop :=
  ∀ j < count, digit j < (lists j).length

set_option maxHeartbeats 2000000 in
private theorem exec_rankColors {B N ptr ranks colors : ℕ} {m : ℕ → ℕ} {vertex digit : ℕ → ℕ} {lists : ℕ → List ℕ}
    (h : RankColorInput m B N ptr ranks colors vertex digit lists) :
    ∃ out t, t ≤ 125*N+25 ∧ HeapExec B rankColors m out t ∧ localVal out .valid ≤ 1 ∧
      (localVal out .valid = 1 ↔ ranksFit N digit lists) ∧
      (∀ j < N, digit j < (lists j).length → out (colors+j) = (lists j).getD (digit j) 0) ∧
      Frame m out (scratchWrites (m 24) rankColorWrites colors N) := by
  let W := scratchWrites (m 24) rankColorWrites colors N
  have hLo := h.colorsLo
  have hHi := h.colorsHi
  have hMT := h.room.1
  have hMB := h.room.2
  have hNb : N ≤ B := by omega
  have hOne : 1 ≤ B := by omega
  let Inv (i : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .valid ≤ 1 ∧
    (localVal s .valid = 1 ↔ ranksFit i digit lists) ∧
    ∀ j < i, digit j < (lists j).length → s (colors+j) = (lists j).getD (digit j) 0
  have hsRoom {s} (f : Frame m s W) : SpillRoom B s := f.scratchRoom h.room hLo
  have hs24 {s} (f : Frame m s W) : s 24 = m 24 := f.scratchBelow (by omega) 24 (by omega)
  have hsInput {s} (f : Frame m s W) (j : ℕ) (hj : j < m 24) : s j = m j := f.scratchBelow (by omega) j (by omega)
  have hsRank {s} (f : Frame m s W) (j : ℕ) (hj : j < N) : s (ranks+j) = m (ranks+j) := by
    have := h.ranksLo; have := h.ranksHi
    exact f _ (by rintro (⟨v, _, he⟩ | ⟨he, _⟩); have := local_ctorIdx_lt v; omega; omega)
  have hset {s} (f : Frame m s W) (v : Local) (x : ℕ) (hv : v ∈ rankColorWrites) : Frame m (updateLocal s v x) W :=
    f.addScratchLocal hMT (by omega) hv x
  have hWriteKeep {s} (f : Frame m s W) (v : Local) (x j : ℕ) :
      updateLocal s v x (colors+j) = s (colors+j) :=
    updateLocal_apply_of_ne (by have := local_ctorIdx_lt v; have := hs24 f; omega)
  have keepCount {s} (f : Frame m s W) : localVal s .vertexCount = N :=
    (f.scratchLocal hMT hLo (by decide)).trans h.countReg
  have keepInvPos {s} {i : ℕ} (hi : Inv i s) (x : ℕ) : Inv i (updateLocal s .pos x) := by
    refine ⟨hset hi.1 .pos x (by decide), ?_⟩
    rw [localVal_update_ne (hsRoom hi.1).1 (by decide : Local.valid ≠ Local.pos)]
    refine ⟨hi.2.1, hi.2.2.1, fun j hj hd => ?_⟩
    exact (hWriteKeep hi.1 .pos x j).trans (hi.2.2.2 j hj hd)
  let ls := fun (p : ℕ) => atIndex (getLocal .valuePtr .+. .lit 1) (getLocal .rank)
  let yes := setIndex (getLocal .colorBase) (getLocal .pos) (ls 0)
  let no := setLocal .valid (.lit 0)
  let test := AddrExpr.read (getLocal .valuePtr) .-. getLocal .rank
  let body := heapSequence [setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .pos)),
    setLocal .valuePtr (atIndex (.reg 18) (getLocal .vertex)),
    setLocal .rank (atIndex (getLocal .rankBase) (getLocal .pos)), .branch test yes no]
  have step : ∀ j < N, ∀ s, Inv j s → localVal s .pos = j →
      ∃ out t, t ≤ 95 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .pos = j := by
    intro j hj s hi hpos
    obtain ⟨pp, hl, hptr, hp0, hp1, hpEnd, hlen, hslice, hval⟩ := h.allowed j hj
    have hbag := h.bagHi
    have hsB : localVal s .bagPtr = ptr := (hi.1.scratchLocal hMT hLo (by decide)).trans h.bagReg
    have hsV : s (ptr+j) = vertex j := (hsInput hi.1 _ (by omega)).trans (h.bagData j hj).1
    let a := updateLocal s .vertex (vertex j)
    have heA : HeapExec B (setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .pos))) s a 14 :=
      exec_setLocal_localIndex (hsRoom hi.1) hsB hpos (by have := h.bagLo; omega) (by omega) hsV (h.bagData j hj).2
    have hfA := hset hi.1 .vertex (vertex j) (by decide)
    have ha18 := hsInput hfA 18 (by omega)
    let b := updateLocal a .valuePtr pp
    have heB : HeapExec B (setLocal .valuePtr (atIndex (.reg 18) (getLocal .vertex))) a b 11 :=
      exec_setLocal_regIndex (hsRoom hfA) ha18 (by decide) (localVal_update_self (hsRoom hi.1).1)
        (show a (m 18+vertex j) = pp from (hsInput hfA _ hptr).trans hp0) hl (by omega) (by omega)
    have hfB := hset hfA .valuePtr pp (by decide)
    have hbR : localVal b .rankBase = ranks := (hfB.scratchLocal hMT hLo (by decide)).trans h.rankBase
    have hbP : localVal b .pos = j := (localVal_update_ne (hsRoom hfA).1 (by decide)).trans
      ((localVal_update_ne (hsRoom hi.1).1 (by decide)).trans hpos)
    have hbD : b (ranks+j) = digit j := (hsRank hfB j hj).trans (h.rankData j hj).1
    have hRlo := h.ranksLo
    have hRhi := h.ranksHi
    let c := updateLocal b .rank (digit j)
    have heC : HeapExec B (setLocal .rank (atIndex (getLocal .rankBase) (getLocal .pos))) b c 14 :=
      exec_setLocal_localIndex (hsRoom hfB) hbR hbP (by omega) (by omega) hbD (h.rankData j hj).2
    have hfC := hset hfB .rank (digit j) (by decide)
    have hcPos : localVal c .pos = j := (localVal_update_ne (hsRoom hfB).1 (by decide)).trans hbP
    have hcPtr : localVal c .valuePtr = pp := (localVal_update_ne (hsRoom hfB).1 (by decide)).trans (localVal_update_self (hsRoom hfA).1)
    have hcRank : localVal c .rank = digit j := localVal_update_self (hsRoom hfB).1
    have hcLen : c pp = (lists j).length := (hsInput hfC _ (by omega)).trans hlen
    have hcVal : localVal c .valid = localVal s .valid := (localVal_update_ne (hsRoom hfB).1 (by decide)).trans
      ((localVal_update_ne (hsRoom hfA).1 (by decide)).trans (localVal_update_ne (hsRoom hi.1).1 (by decide)))
    have keepC (i : ℕ) : c (colors+i) = s (colors+i) :=
      (hWriteKeep hfB .rank (digit j) i).trans ((hWriteKeep hfA .valuePtr pp i).trans (hWriteKeep hi.1 .vertex (vertex j) i))
    have hptrB : pp ≤ B := by omega
    have htest : TestAllowed B c test := by
      refine ⟨⟨⟨getLocal_bounds (hsRoom hfC) (hcPtr.trans_le hptrB), ?_, ?_⟩,
        getLocal_bounds (hsRoom hfC) (hcRank.trans_le (h.rankData j hj).2)⟩, by decide⟩
      · simpa only [getLocal_eval,hcPtr] using hp1
      · rw [getLocal_eval,hcPtr,hcLen]; omega
    have htestEq : test.eval c = (lists j).length-digit j := by
      change c (localVal c .valuePtr)-localVal c .rank = _; rw [hcPtr,hcLen,hcRank]
    by_cases hJ : digit j < (lists j).length
    · have hv : c (pp+1+digit j) = (lists j).getD (digit j) 0 :=
        (hsInput hfC _ (by omega)).trans (hslice _ hJ)
      let addr := (getLocal .valuePtr .+. .lit 1) .+. getLocal .rank
      have hAddr : addr.eval c = pp+1+digit j := by
        change localVal c .valuePtr+1+localVal c .rank = _; rw [hcPtr,hcRank]
      have hls : (ls 0).bounds c B := by
        refine ⟨⟨⟨getLocal_bounds (hsRoom hfC) (hcPtr.trans_le hptrB), hOne, ?_⟩,
          getLocal_bounds (hsRoom hfC) (hcRank.trans_le (h.rankData j hj).2), ?_⟩, ?_, ?_⟩
        · change localVal c .valuePtr+1 ≤ B; rw [hcPtr]; omega
        · change addr.eval c ≤ B; rw [hAddr]; omega
        · change 64 ≤ addr.eval c; rw [hAddr]; omega
        · change c (addr.eval c) ≤ B; rw [hAddr,hv]; exact hval _ hJ
      let out := Function.update c (colors+j) ((lists j).getD (digit j) 0)
      have heO : HeapExec B yes c out 22 := exec_setIndex_local (hsRoom hfC)
        ((hfC.scratchLocal hMT hLo (v := .colorBase) (by decide)).trans h.colorBase) hcPos
        (by omega) (by omega) hls (by decide) (by change c (addr.eval c) = _; rw [hAddr,hv])
      have he := heA.seq (heB.seq (heC.seq ((HeapExec.branch_true (no := no) htest (htestEq.trans_ne (by omega)) heO).seq HeapExec.nop)))
      have hfO := hfC.addScratchIndex hj ((lists j).getD (digit j) 0)
      have keep (v : Local) : localVal out v = localVal c v := by
        have ho24 : out 24 = m 24 := hs24 hfO
        have hc24 : c 24 = m 24 := hs24 hfC
        unfold localVal
        rw [ho24, hc24]
        exact Function.update_of_ne (by have := local_ctorIdx_lt v; omega) ..
      have hfit : ranksFit (j+1) digit lists ↔ ranksFit j digit lists := by
        constructor
        · intro h i hi; exact h i (by omega)
        · intro h i hi; by_cases he : i=j
          · simpa [he] using hJ
          · exact h i (by omega)
      refine ⟨out, _, (by decide), he, ⟨hfO, ?_, ?_, ?_⟩, (keep .pos).trans hcPos⟩
      · rw [keep,hcVal]; exact hi.2.1
      · rw [keep,hcVal,hfit]; exact hi.2.2.1
      · intro i hi' hdi
        by_cases e : i = j
        · subst i; exact Function.update_self ..
        · exact (Function.update_of_ne (by omega) ..).trans ((keepC i).trans (hi.2.2.2 i (by omega) hdi))
    · let out := updateLocal c .valid 0
      have heO : HeapExec B no c out 5 := exec_setLocal_bit (hsRoom hfC) (Nat.zero_le _)
      have hfO := hset hfC .valid 0 (by decide)
      have he := heA.seq (heB.seq (heC.seq ((HeapExec.branch_false (yes := yes) htest (htestEq.trans (by omega)) heO).seq HeapExec.nop)))
      have hnfit : ¬ ranksFit (j+1) digit lists := fun hf => hJ (hf j (by omega))
      have hbit : localVal out .valid = 0 := localVal_update_self (hsRoom hfC).1
      refine ⟨out, _, (by decide), he, ⟨hfO, by omega, by simp [hbit,hnfit], ?_⟩,
        (localVal_update_ne (hsRoom hfC).1 (by decide)).trans hcPos⟩
      intro i hi' hdi
      have hlt : i < j := by
        by_contra! hn
        have he : i = j := by omega
        subst i
        exact hJ hdi
      exact (hWriteKeep hfC .valid 0 i).trans ((keepC i).trans (hi.2.2.2 i hlt hdi))
  have hrun := exec_loopRange .pos (getLocal .vertexCount) body Inv hNb (by decide)
    (fun _ _ hm => hsRoom hm.1)
    (fun _ _ hm => ⟨getLocal_bounds (hsRoom hm.1) ((keepCount hm.1).trans_le hNb), keepCount hm.1⟩)
    (fun s hm => keepInvPos hm 0) step (fun i _ _ hm _ => keepInvPos hm (i+1))
  let start := updateLocal m .valid 1
  have hs := exec_setLocal_bit (dest := .valid) h.room hOne
  have hsInit : Inv 0 start := by
    refine ⟨hset (Frame.refl m W) .valid 1 (by decide), ?_⟩
    rw [localVal_update_self hMT]
    simp [ranksFit]
  obtain ⟨out, t, ht, he, ho, _⟩ := hrun start hsInit
  refine ⟨out, 5+t, ?_, hs.seq he, ho.2.1, ho.2.2.1, ho.2.2.2, ho.1⟩
  change t ≤ N*(9+95+10+2)+9+5+1 at ht
  omega
private theorem AddrExpr.atIndex_bounds {B : ℕ} {s : ℕ → ℕ} {l r : AddrExpr} {x y z : ℕ}
    (hl : l.bounds s B) (hr : r.bounds s B) (hx : l.eval s = x) (hy : r.eval s = y)
    (hlo : 64 ≤ x+y) (hli : x+y ≤ B) (hz : s (x+y) = z) (hzB : z ≤ B) :
    (atIndex l r).bounds s B ∧ (atIndex l r).eval s = z := by
  have he : (l .+. r).eval s = x+y := by change l.eval s+r.eval s = _; rw [hx, hy]
  refine ⟨⟨⟨hl, hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · change (l .+. r).eval s ≤ B; rwa [he]
  · rwa [he]
  · rw [he,hz]; exact hzB
  · change s ((l .+. r).eval s) = z; rwa [he]

private theorem guardedDifference {B : ℕ} {s : ℕ → ℕ} {u v : Local} {x y : ℕ}
    (hr : SpillRoom B s) (hu : localVal s u = x) (hv : localVal s v = y) (hx : x ≤ B) (hy : y ≤ B) :
    let test := (getLocal u .-. getLocal v) .+. (getLocal v .-. getLocal u)
    TestAllowed B s test ∧ (test.eval s = 0 ↔ x = y) := by
  let test := (getLocal u .-. getLocal v) .+. (getLocal v .-. getLocal u)
  have huB := getLocal_bounds hr (hu.trans_le hx)
  have hvB := getLocal_bounds hr (hv.trans_le hy)
  have he : test.eval s = (x-y)+(y-x) := by
    change (localVal s u-localVal s v)+(localVal s v-localVal s u) = _; rw [hu,hv]
  have hf : test.bounds s B := ⟨⟨huB,hvB⟩,⟨hvB,huB⟩, by change test.eval s ≤ B; rw [he]; omega⟩
  exact ⟨⟨hf, by change (29 : ℕ) ≤ 64; decide⟩, by rw [he]; omega⟩

private theorem Frame.addLocal {m s : ℕ → ℕ} {vs : List Local} {v : Local}
    (h : Frame m s (localsWritten (m 24) vs)) (hr : 64 ≤ m 24) (hv : v ∈ vs) (x : ℕ) :
    Frame m (updateLocal s v x) (localsWritten (m 24) vs) := by
  apply h.trans
  have hf := updateLocal_frame s v x
  rw [h.belowLocal 24 (by omega)] at hf
  apply hf.mono
  rintro i ⟨w, hw, he⟩
  simp only [List.mem_singleton] at hw
  subst w
  exact ⟨v,hv,he⟩

private def edgeInnerWrites : List Local := [.j,.vertex,.color,.valid]
private def colorDiff : AddrExpr := (getLocal .leftColor .-. getLocal .color) .+. (getLocal .color .-. getLocal .leftColor)
private def edgeInnerBody : HeapStmt := heapSequence [
  setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .j)),
  .branch (atIndex (getLocal .shift) (getLocal .vertex))
    (heapSequence [setLocal .color (atIndex (getLocal .colorBase) (getLocal .j)),
      .branch colorDiff .nop (setLocal .valid (.lit 0))]) .nop]

private structure EdgeInnerInput (m : ℕ → ℕ) (B N bp cp shift left : ℕ)
    (vertex color adjacent : ℕ → ℕ) : Prop where
  room : SpillRoom B m
  count : localVal m .vertexCount = N
  bagPtr : localVal m .bagPtr = bp
  colorPtr : localVal m .colorBase = cp
  shiftReg : localVal m .shift = shift
  leftReg : localVal m .leftColor = left
  bit : localVal m .valid ≤ 1
  leftB : left ≤ B
  bagLo : 64 ≤ bp
  bagHi : bp+N ≤ m 24
  colorLo : m 24+64 ≤ cp
  colorHi : cp+N ≤ B
  shiftLo : 64 ≤ shift
  shiftData : ∀ j < N, shift+vertex j < m 24 ∧ m (shift+vertex j) = adjacent j ∧ adjacent j ≤ 1
  vertices : ∀ j < N, m (bp+j) = vertex j
  colors : ∀ j < N, m (cp+j) = color j ∧ color j ≤ B

private def pairOK (a x y : ℕ) : Prop := a ≠ 0 → x ≠ y

set_option maxHeartbeats 2200000 in
private theorem exec_edgeInner {B N bp cp shift left : ℕ} {m : ℕ → ℕ} {vertex color adjacent : ℕ → ℕ}
    (h : EdgeInnerInput m B N bp cp shift left vertex color adjacent) :
    ∃ out t, t ≤ 100*N+20 ∧ HeapExec B (loopRange .j (getLocal .vertexCount) edgeInnerBody) m out t ∧
      localVal out .valid ≤ 1 ∧ (localVal out .valid = 1 ↔
        localVal m .valid = 1 ∧ ∀ j < N, pairOK (adjacent j) left (color j)) ∧
      Frame m out (localsWritten (m 24) edgeInnerWrites) := by
  let W := localsWritten (m 24) edgeInnerWrites
  have hlo := h.room.1
  have hhi := h.room.2
  have hcp := h.colorHi
  have hcpLo := h.colorLo
  have hNb : N ≤ B := by omega
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .valid ≤ 1 ∧
    (localVal s .valid = 1 ↔ localVal m .valid = 1 ∧ ∀ k < j, pairOK (adjacent k) left (color k))
  have room {s} (hs : Frame m s W) : SpillRoom B s := hs.spillRoom h.room
  have below {s} (hs : Frame m s W) (i : ℕ) (hi : i < m 24) : s i = m i := hs.belowLocal _ (by omega)
  have getCol {s} (hs : Frame m s W) (i : ℕ) : s (cp+i) = m (cp+i) := by
    apply hs; rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega
  have keepInv {s j} (hs : Inv j s) (x : ℕ) : Inv j (updateLocal s .j x) := by
    refine ⟨hs.1.addLocal hlo (by decide) x, ?_⟩
    rw [localVal_update_ne (room hs.1).1 (by decide : Local.valid ≠ Local.j)]
    exact hs.2
  have step : ∀ j < N, ∀ s, Inv j s → localVal s .j = j →
      ∃ out t, t ≤ 75 ∧ HeapExec B edgeInnerBody s out t ∧ Inv (j+1) out ∧ localVal out .j = j := by
    intro j hj s hs hsJ
    have hbp := h.bagHi
    have hz := h.shiftData j hj
    have hV := (below hs.1 (bp+j) (by omega)).trans (h.vertices j hj)
    let u := updateLocal s .vertex (vertex j)
    have heU : HeapExec B (setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .j))) s u 14 :=
      exec_setLocal_localIndex (room hs.1) ((hs.1.keepsLocal hlo (by decide)).trans h.bagPtr) hsJ
        (by have := h.bagLo; omega) (by omega) hV (by omega)
    have hfU := hs.1.addLocal (v := .vertex) hlo (by decide) (vertex j)
    have huV : localVal u .vertex = vertex j := localVal_update_self (room hs.1).1
    have huJ : localVal u .j = j := (localVal_update_ne (room hs.1).1 (by decide)).trans hsJ
    have huOK : localVal u .valid = localVal s .valid := localVal_update_ne (room hs.1).1 (by decide)
    have hAD := localIndex_bounds (r := .shift) (v := .vertex) (room hfU)
      ((hfU.keepsLocal hlo (by decide)).trans h.shiftReg) huV (by have := h.shiftLo; omega) (by omega)
      ((below hfU _ hz.1).trans hz.2.1) (by omega : adjacent j ≤ B)
    have hTest : TestAllowed B u (atIndex (getLocal .shift) (getLocal .vertex)) := ⟨hAD.1,by decide⟩
    have complete (hpair : pairOK (adjacent j) left (color j)) :
        (∀ k < j, pairOK (adjacent k) left (color k)) ↔ ∀ k < j+1, pairOK (adjacent k) left (color k) := by
      constructor
      · intro hh k hk
        by_cases he : k=j
        · rwa [he]
        · exact hh k (by omega)
      · intro hh k hk; exact hh k (by omega)
    by_cases ha : adjacent j = 0
    · have he := heU.seq ((HeapExec.branch_false (yes := heapSequence [setLocal .color (atIndex (getLocal .colorBase) (getLocal .j)),
          .branch colorDiff .nop (setLocal .valid (.lit 0))]) hTest (hAD.2.trans ha) HeapExec.nop).seq HeapExec.nop)
      refine ⟨u, _, (by decide), he, ⟨hfU, huOK.trans_le hs.2.1, ?_⟩, huJ⟩
      rw [huOK,hs.2.2, complete (fun hne => (hne ha).elim)]
    · let v := updateLocal u .color (color j)
      have heV : HeapExec B (setLocal .color (atIndex (getLocal .colorBase) (getLocal .j))) u v 14 :=
        exec_setLocal_localIndex (room hfU) ((hfU.keepsLocal hlo (by decide)).trans h.colorPtr) huJ
          (by omega) (by omega) ((getCol hfU j).trans (h.colors j hj).1) (h.colors j hj).2
      have hfV := hfU.addLocal (v := .color) hlo (by decide) (color j)
      have hvJ : localVal v .j = j := (localVal_update_ne (room hfU).1 (by decide)).trans huJ
      have hvOK : localVal v .valid = localVal s .valid := (localVal_update_ne (room hfU).1 (by decide)).trans huOK
      have hdif := guardedDifference (v := .color) (u := .leftColor) (room hfV)
        ((hfV.keepsLocal hlo (by decide)).trans h.leftReg) (localVal_update_self (room hfU).1) h.leftB (h.colors j hj).2
      by_cases heq : left = color j
      · let out := updateLocal v .valid 0
        have heO : HeapExec B (setLocal .valid (.lit 0)) v out 5 := exec_setLocal_bit (room hfV) (Nat.zero_le _)
        have hfO := hfV.addLocal (v := .valid) hlo (by decide) 0
        have hrun := heU.seq ((HeapExec.branch_true (no := HeapStmt.nop) hTest (hAD.2.trans_ne ha)
          (heV.seq ((HeapExec.branch_false (yes := HeapStmt.nop) hdif.1 (hdif.2.mpr heq) heO).seq HeapExec.nop))).seq HeapExec.nop)
        have ho : localVal out .valid = 0 := localVal_update_self (room hfV).1
        have hno : ¬ (∀ k < j+1, pairOK (adjacent k) left (color k)) := fun hh => hh j (by omega) ha heq
        exact ⟨out, _, by decide, hrun, ⟨hfO, by omega, by
          rw [ho]
          exact ⟨fun h => (by omega : False).elim, fun h => (hno h.2).elim⟩⟩,
          (localVal_update_ne (room hfV).1 (by decide)).trans hvJ⟩
      · have hrun := heU.seq ((HeapExec.branch_true (no := HeapStmt.nop) hTest (hAD.2.trans_ne ha)
          (heV.seq ((HeapExec.branch_true (no := setLocal .valid (.lit 0)) hdif.1 (fun he => heq (hdif.2.mp he)) HeapExec.nop).seq HeapExec.nop))).seq HeapExec.nop)
        refine ⟨v, _, (by decide), hrun, ⟨hfV, hvOK.trans_le hs.2.1, ?_⟩, hvJ⟩
        rw [hvOK,hs.2.2,complete (fun _ => heq)]
  have hrun := exec_loopRange .j (getLocal .vertexCount) edgeInnerBody Inv hNb (by decide)
    (fun _ _ hs => room hs.1)
    (fun _ s hs => by
      have hn := (hs.1.keepsLocal hlo (v := .vertexCount) (by decide)).trans h.count
      exact ⟨getLocal_bounds (room hs.1) (hn.trans_le hNb),hn⟩)
    (fun _ hs => keepInv hs 0) step (fun i _ _ hs _ => keepInv hs (i+1))
  obtain ⟨out, t, ht, he, hO, _⟩ := hrun m ⟨Frame.refl m W, h.bit, by simp⟩
  change t ≤ N*(9+75+10+2)+9+5+1 at ht
  exact ⟨out, t, by omega, he, hO.2.1, hO.2.2, hO.1⟩
private def edgeWrites : List Local := [.i, .leftColor, .shift, .productFuel] ++ edgeInnerWrites

private structure EdgeInput (m : ℕ → ℕ) (B N bp cp graph n : ℕ) (vertex color : ℕ → ℕ)
    (edge : ℕ → ℕ → ℕ) : Prop where
  room : SpillRoom B m
  countReg : localVal m .vertexCount = N
  bagReg : localVal m .bagPtr = bp
  colorReg : localVal m .colorBase = cp
  graphReg : m 17 = graph
  nReg : m 16 = n
  graphLo : 64 ≤ graph
  graphHi : graph+n*n ≤ m 24
  bagLo : 64 ≤ bp
  bagHi : bp+N ≤ m 24
  colorLo : m 24+64 ≤ cp
  colorHi : cp+N ≤ B
  bit : localVal m .valid ≤ 1
  vertices : ∀ j < N, m (bp+j) = vertex j ∧ vertex j < n
  colors : ∀ j < N, m (cp+j) = color j ∧ color j ≤ B
  edges : ∀ i < N, ∀ j < N, m (graph+n*vertex i+vertex j) = edge i j ∧ edge i j ≤ 1

private def allPairsOK (outer inner : ℕ) (color : ℕ → ℕ) (edge : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < outer, ∀ j < inner, pairOK (edge i j) (color i) (color j)

set_option maxHeartbeats 2500000 in
private theorem exec_edgesRespectColors {B N bp cp graph n : ℕ} {m : ℕ → ℕ} {vertex color : ℕ → ℕ}
    {edge : ℕ → ℕ → ℕ} (h : EdgeInput m B N bp cp graph n vertex color edge) :
    ∃ out t, t ≤ N*(140+26*n+100*N)+20 ∧ HeapExec B edgesRespectColors m out t ∧
      localVal out .valid ≤ 1 ∧ (localVal out .valid = 1 ↔ localVal m .valid = 1 ∧ allPairsOK N N color edge) ∧
      Frame m out (localsWritten (m 24) edgeWrites) := by
  let W := localsWritten (m 24) edgeWrites
  have hml := h.room.1
  have hmh := h.room.2
  have hc := h.colorHi
  have hcl := h.colorLo
  have hbl := h.bagLo
  have hbh := h.bagHi
  have hgl := h.graphLo
  have hgh := h.graphHi
  have hn : n ≤ B := (Nat.le_mul_self n).trans (by omega)
  have hN : N ≤ B := by omega
  let Inv (i : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .valid ≤ 1 ∧
    (localVal s .valid = 1 ↔ localVal m .valid = 1 ∧ allPairsOK i N color edge)
  have below {s} (hs : Frame m s W) (i : ℕ) (hl : i < m 24) : s i = m i := hs.belowLocal _ (by omega)
  have h24 {s} (hs : Frame m s W) : s 24 = m 24 := below hs 24 (by omega)
  have stableColor {s} (hs : Frame m s W) (j : ℕ) : s (cp+j) = m (cp+j) := by
    apply hs; rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega
  have keepInv {i s} (hs : Inv i s) (v : ℕ) : Inv i (updateLocal s .i v) := by
    refine ⟨hs.1.addLocal hml (by decide) v, ?_⟩
    rw [localVal_update_ne (hs.1.spillRoom h.room).1 (by decide : Local.valid ≠ Local.i)]
    exact hs.2
  let outerBody := heapSequence [setLocal .leftColor (atIndex (getLocal .colorBase) (getLocal .i)),
    evalProduct .shift (.reg 16) (atIndex (getLocal .bagPtr) (getLocal .i)),
    setLocal .shift (getLocal .shift .+. .reg 17), loopRange .j (getLocal .vertexCount) edgeInnerBody]
  have hStep : ∀ i < N, ∀ s, Inv i s → localVal s .i = i →
      ∃ out t, t ≤ 119+26*n+100*N ∧ HeapExec B outerBody s out t ∧ Inv (i+1) out ∧ localVal out .i = i := by
    intro i hi s hiS hiVal
    have hCs := (hiS.1.keepsLocal hml (by decide)).trans h.colorReg
    have hColor := (stableColor hiS.1 i).trans (h.colors i hi).1
    let u := updateLocal s .leftColor (color i)
    have heU : HeapExec B (setLocal .leftColor (atIndex (getLocal .colorBase) (getLocal .i))) s u 14 :=
      exec_setLocal_localIndex (hiS.1.spillRoom h.room) hCs hiVal (by omega) (by omega) hColor (h.colors i hi).2
    have hu := hiS.1.addLocal (v := .leftColor) hml (by decide) (color i)
    have huI : localVal u .i = i := (localVal_update_ne (hiS.1.spillRoom h.room).1 (by decide)).trans hiVal
    have hV := h.vertices i hi
    have hP := Nat.mul_le_mul_left n hV.2.le
    let small := atIndex (getLocal .bagPtr) (getLocal .i)
    have hSmall := localIndex_bounds (hu.spillRoom h.room) ((hu.keepsLocal hml (v := .bagPtr) (by decide)).trans h.bagReg)
      huI (by omega) (by omega) ((below hu _ (by omega)).trans hV.1) (by omega : vertex i ≤ B)
    have hu16 : u 16 = n := (below hu 16 (by omega)).trans h.nReg
    have hSmallVal : small.eval u = vertex i := hSmall.2
    let v := writeProduct u .shift (n*vertex i) 0
    obtain ⟨tv, htv, heV⟩ := exec_evalProduct .shift (.reg 16) small (hu.spillRoom h.room) (by decide) hSmall.1
      (by decide) (by decide) (fun x k => by
        have hF := hu.addLocal (v := .productFuel) hml (by decide) k
        have hF' := hF.addLocal (v := .shift) hml (by decide) x
        have he := (below hF' 16 (by omega)).trans h.nReg
        exact ⟨⟨by decide, he.trans_le hn⟩, he.trans ((below hu 16 (by omega)).trans h.nReg).symm⟩)
      (by change u 16 * small.eval u ≤ B; rw [hSmallVal, hu16]; omega)
    have hvExec : HeapExec B (evalProduct .shift (.reg 16) small) u v tv := by
      change HeapExec B (evalProduct .shift (.reg 16) small) u (writeProduct u .shift (u 16*small.eval u) 0) tv at heV
      rw [hu16,hSmallVal] at heV
      exact heV
    change tv ≤ 14+5+small.eval u*(1+25)+8 at htv
    rw [hSmallVal] at htv
    have hv := (hu.addLocal (v := .productFuel) hml (by decide) 0).addLocal (v := .shift) hml (by decide) (n*vertex i)
    let w := updateLocal v .shift (n*vertex i+graph)
    have heW : HeapExec B (setLocal .shift (getLocal .shift .+. .reg 17)) v w 10 :=
      exec_setLocal_localReg (hv.spillRoom h.room) (writeProduct_dest (hu.spillRoom h.room).1)
        ((below hv 17 (by omega)).trans h.graphReg) (by decide) (by omega)
    have hw := hv.addLocal (v := .shift) hml (by decide) (n*vertex i+graph)
    have hvF := writeProduct_frame (hu.spillRoom h.room).1 .shift (n*vertex i) 0
    have unchanged (loc : Local) (hS : loc ≠ .shift) (hP : loc ≠ .productFuel) (hC : loc ≠ .leftColor) :
        localVal w loc = localVal s loc :=
      (localVal_update_ne (hv.spillRoom h.room).1 hS).trans ((hvF.keepsLocal (hu.spillRoom h.room).1
        (by simp [hS,hP])).trans (localVal_update_ne (hiS.1.spillRoom h.room).1 hC))
    have hwBit := unchanged .valid (by decide) (by decide) (by decide)
    have hwLeft : localVal w .leftColor = color i := (localVal_update_ne (hv.spillRoom h.room).1 (by decide)).trans
      ((hvF.keepsLocal (hu.spillRoom h.room).1 (by decide)).trans (localVal_update_self (hiS.1.spillRoom h.room).1))
    have hinner : EdgeInnerInput w B N bp cp (n*vertex i+graph) (color i) vertex color (edge i) := by
      refine ⟨hw.spillRoom h.room, (hw.keepsLocal hml (by decide)).trans h.countReg,
        (hw.keepsLocal hml (by decide)).trans h.bagReg, (hw.keepsLocal hml (by decide)).trans h.colorReg,
        localVal_update_self (hv.spillRoom h.room).1, hwLeft, hwBit.trans_le hiS.2.1, (h.colors i hi).2, hbl,
        ?_, ?_, hc, by omega, ?_, ?_, ?_⟩
      · rw [show w 24 = m 24 from h24 hw]; exact hbh
      · rw [show w 24 = m 24 from h24 hw]; exact hcl
      · intro j hj
        have hJ := (h.vertices j hj).2
        have hmul : n*vertex i+n ≤ n*n := by
          calc
            n*vertex i+n = n*(vertex i+1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        have had : n*vertex i+graph+vertex j < m 24 := by omega
        refine ⟨had.trans_eq (h24 hw).symm, ?_, (h.edges i hi j hj).2⟩
        exact (below hw _ had).trans (by rw [Nat.add_comm (n*vertex i) graph]; exact (h.edges i hi j hj).1)
      · intro j hj; exact (below hw _ (by omega)).trans (h.vertices j hj).1
      · intro j hj; exact ⟨(stableColor hw j).trans (h.colors j hj).1, (h.colors j hj).2⟩
    obtain ⟨out, t, ht, heInner, hoBit, ho, hf⟩ := exec_edgeInner hinner
    have hfo : Frame m out W := hw.trans (hf.mono (by
      rintro i ⟨v, hv, he⟩
      exact ⟨v,List.mem_append_right _ hv,he.trans (congrArg (·+v.ctorIdx) (h24 hw))⟩))
    have hrun := heU.seq (hvExec.seq (heW.seq (heInner.seq HeapExec.nop)))
    refine ⟨out, _, ?_, hrun, ⟨hfo, hoBit, ?_⟩, (hf.keepsLocal (hw.spillRoom h.room).1 (by decide)).trans
      ((unchanged .i (by decide) (by decide) (by decide)).trans hiVal)⟩
    · change 14+(tv+(10+(t+0))) ≤ _; omega
    · rw [ho,hwBit,hiS.2.2]
      constructor
      · rintro ⟨⟨hs, hpre⟩, hrow⟩
        refine ⟨hs, fun a ha j hj => ?_⟩
        by_cases he : a=i
        · subst a; exact hrow j hj
        · exact hpre a (by omega) j hj
      · rintro ⟨hs,hall⟩
        exact ⟨⟨hs,fun a ha => hall a (by omega)⟩, hall i (by omega)⟩
  have hh := exec_loopRange .i (getLocal .vertexCount) outerBody Inv hN (by decide)
    (fun _ _ hs => hs.1.spillRoom h.room)
    (fun _ s hs => by
      have hx := (hs.1.keepsLocal hml (v := .vertexCount) (by decide)).trans h.countReg
      exact ⟨getLocal_bounds (hs.1.spillRoom h.room) (hx.trans_le hN),hx⟩)
    (fun _ hs => keepInv hs 0) hStep (fun i _ _ hs _ => keepInv hs (i+1))
  obtain ⟨out, t, ht, he, ho, _⟩ := hh m ⟨Frame.refl m W, h.bit, by simp [allPairsOK]⟩
  change t ≤ N*(9+(119+26*n+100*N)+10+2)+9+5+1 at ht
  have hcoef : 9+(119+26*n+100*N)+10+2 ≤ 141+26*n+100*N := by omega
  refine ⟨out, t, ?_, he, ho.2.1, ho.2.2, ho.1⟩
  have hle : N*(9+(119+26*n+100*N)+10+2) ≤ N*(140+26*n+100*N) := by
    apply Nat.mul_le_mul_left; omega
  omega
private def selectedDigits (terms : List (ℕ × Bool)) : List ℕ :=
  terms.filterMap fun (d,b) => if b then some d else none

private theorem selectedDigits_len (terms : List (ℕ × Bool)) : (selectedDigits terms).length ≤ terms.length :=
  List.length_filterMap_le _ _

private theorem selectedDigits_small {a : ℕ} {terms : List (ℕ × Bool)}
    (h : ∀ p ∈ terms, p.1 < a) : ∀ d ∈ selectedDigits terms, d < a := by
  intro d hd
  obtain ⟨⟨x,b⟩,hm,he⟩ := List.mem_filterMap.mp hd
  cases b <;> simp at he
  subst d; exact h _ hm

private def maskedKey (a : ℕ) (terms : List (ℕ × Bool)) : ℕ := Nat.ofDigits a (selectedDigits terms)

private theorem maskedKey_drop {a : ℕ} (terms : List (ℕ × Bool)) {i : ℕ} (hi : i < terms.length) :
    maskedKey a (terms.drop i) =
      if terms[i].2 then terms[i].1 + a*maskedKey a (terms.drop (i+1)) else maskedKey a (terms.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons hi]
  by_cases h : terms[i].2 <;> simp [maskedKey, selectedDigits, h, Nat.ofDigits_cons]

private theorem maskedKey_lt {a : ℕ} (ha : 0 < a) (terms : List (ℕ × Bool)) (i : ℕ)
    (h : ∀ p ∈ terms, p.1 < a) : maskedKey a (terms.drop i) < a^terms.length := by
  apply (digits_code_lt ha _ (selectedDigits_small (fun p hp => h p (List.mem_of_mem_drop hp)))).trans_le
  exact Nat.pow_le_pow_right ha ((selectedDigits_len _).trans (by simp))

private def keyWrites : List Local := [.key, .pos, .vertex, .added, .productFuel]

private structure KeyInput (m : ℕ → ℕ) (B a bp rp mp : ℕ) (vertices : ℕ → ℕ) (terms : List (ℕ × Bool)) : Prop where
  room : SpillRoom B m
  radix : m 19 = a
  radix_pos : 0 < a
  radix_bound : a ≤ B
  capacity : a^terms.length ≤ B
  countReg : localVal m .vertexCount = terms.length
  bagReg : localVal m .bagPtr = bp
  ranksReg : localVal m .rankBase = rp
  maskReg : localVal m .maskBase = mp
  bagLo : 64 ≤ bp
  bagHi : bp+terms.length ≤ m 24
  ranksLo : m 24+64 ≤ rp
  ranksHi : rp+terms.length ≤ B
  maskLo : m 24+64 ≤ mp
  data : ∀ j : Fin terms.length, m (bp+j.val) = vertices j.val ∧ m (rp+j.val) = terms[j.val].1 ∧
      mp+vertices j.val ≤ B ∧ m (mp+vertices j.val) = if terms[j.val].2 then 1 else 0
  digits : ∀ x ∈ terms, x.1 < a

private def keyLoopBody : HeapStmt := heapSequence [decLocal .pos,
  setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .pos)),
  .branch (atIndex (getLocal .maskBase) (getLocal .vertex)) (heapSequence [
    setLocal .added (getLocal .key), evalProduct .key (getLocal .added) (.reg 19),
    setLocal .key (getLocal .key .+. atIndex (getLocal .rankBase) (getLocal .pos))]) .nop]

set_option maxHeartbeats 2200000 in
private theorem exec_separatorKey {B a bp rp mp : ℕ} {m : ℕ → ℕ} {vertices : ℕ → ℕ} {terms : List (ℕ×Bool)}
    (h : KeyInput m B a bp rp mp vertices terms) :
    ∃ out t, t ≤ terms.length*(29*a+110)+25 ∧ HeapExec B separatorKey m out t ∧
      localVal out .key = maskedKey a terms ∧ Frame m out (localsWritten (m 24) keyWrites) := by
  let W := localsWritten (m 24) keyWrites
  have hlo := h.room.1
  have hhi := h.room.2
  have hB := h.bagHi
  have hLb := h.bagLo
  have hRb := h.ranksHi
  have hRl := h.ranksLo
  have hMl := h.maskLo
  have hlen : terms.length ≤ B := by omega
  have hOne : 1 ≤ B := h.radix_pos.trans_le h.radix_bound
  have hk i := (maskedKey_lt h.radix_pos terms i h.digits).le.trans h.capacity
  have below {s} (hf : Frame m s W) (i : ℕ) (hi : i < m 24) : s i = m i := hf.belowLocal _ (by omega)
  have upper {s} (hf : Frame m s W) (i : ℕ) (hi : m 24+64 ≤ i) : s i = m i := by
    apply hf; rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega
  let Inv (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .pos ≤ terms.length ∧
    localVal s .key = maskedKey a (terms.drop (localVal s .pos))
  have hstep (k : ℕ) : HeapSpec B keyLoopBody
      (fun s => Inv s ∧ (getLocal .pos).eval s ≠ 0 ∧ localVal s .pos ≤ k)
      (fun s => Inv s ∧ localVal s .pos < k) (29*a+104) := by
    rintro s ⟨⟨hf, hpos, hkey⟩, hnz, hkpos⟩
    let i := localVal s .pos-1
    have hi : i < terms.length := by change localVal s .pos ≠ 0 at hnz; omega
    have hi' : localVal s .pos = i+1 := by change localVal s .pos ≠ 0 at hnz; omega
    have hkey' : localVal s .key = maskedKey a (terms.drop (i+1)) := by rw [← hi']; exact hkey
    let u := updateLocal s .pos i
    have heU : HeapExec B (decLocal .pos) s u 10 := decLocal_exec (hf.spillRoom h.room) (hpos.trans hlen) hOne
    have hu := hf.addLocal (v := .pos) hlo (by decide) i
    have huPos : localVal u .pos = i := localVal_update_self (hf.spillRoom h.room).1
    have hd := h.data ⟨i,hi⟩
    have hvB : vertices i ≤ B := by
      have hh : mp+vertices i ≤ B := hd.2.2.1
      omega
    let v := updateLocal u .vertex (vertices i)
    have heV : HeapExec B (setLocal .vertex (atIndex (getLocal .bagPtr) (getLocal .pos))) u v 14 :=
      exec_setLocal_localIndex (hu.spillRoom h.room) ((hu.keepsLocal hlo (by decide)).trans h.bagReg) huPos
        (by omega) (by omega) ((below hu _ (by omega)).trans hd.1) hvB
    have hv := hu.addLocal (v := .vertex) hlo (by decide) (vertices i)
    have hvPos : localVal v .pos = i := (localVal_update_ne (hu.spillRoom h.room).1 (by decide)).trans huPos
    have hvKey : localVal v .key = maskedKey a (terms.drop (i+1)) :=
      (localVal_update_ne (hu.spillRoom h.room).1 (by decide)).trans ((localVal_update_ne (hf.spillRoom h.room).1 (by decide)).trans hkey')
    let bit := if terms[i].2 then (1 : ℕ) else 0
    have hbB : bit ≤ B := by dsimp [bit]; split <;> omega
    let guard := atIndex (getLocal .maskBase) (getLocal .vertex)
    have hE := localIndex_bounds (v := .vertex) (r := .maskBase) (hv.spillRoom h.room)
      ((hv.keepsLocal hlo (by decide)).trans h.maskReg) (localVal_update_self (hu.spillRoom h.room).1)
      (by omega) hd.2.2.1 ((upper hv _ (by omega)).trans hd.2.2.2) hbB
    have hG : TestAllowed B v guard := ⟨hE.1,by decide⟩
    let yes := heapSequence [setLocal .added (getLocal .key), evalProduct .key (getLocal .added) (.reg 19),
      setLocal .key (getLocal .key .+. atIndex (getLocal .rankBase) (getLocal .pos))]
    by_cases he : terms[i].2
    · have hGoal := maskedKey_drop (a := a) terms hi
      rw [if_pos he] at hGoal
      let w := updateLocal v .added (maskedKey a (terms.drop (i+1)))
      have heW : HeapExec B (setLocal .added (getLocal .key)) v w 8 :=
        exec_setLocal_fromLocal (hv.spillRoom h.room) hvKey (hk (i+1))
      have hw := hv.addLocal (v := .added) hlo (by decide) (maskedKey a (terms.drop (i+1)))
      let z := writeProduct w .key (maskedKey a (terms.drop (i+1))*a) 0
      have hxB : maskedKey a (terms.drop (i+1))*a ≤ B := by
        have := hk i
        rw [hGoal] at this
        rw [Nat.mul_comm]; omega
      obtain ⟨t, ht, heZ⟩ := exec_product_localReg (dest := .key) (src := .added) (reg := 19)
        (hw.spillRoom h.room) (localVal_update_self (hv.spillRoom h.room).1) ((below hw 19 (by omega)).trans h.radix)
        (by decide) (by decide) (by decide) (hk (i+1)) h.radix_bound hxB
      have hz : Frame m z W := (hw.addLocal (v := .productFuel) hlo (by decide) 0).addLocal (v := .key) hlo (by decide) _
      have hvF := writeProduct_frame (hw.spillRoom h.room).1 .key (maskedKey a (terms.drop (i+1))*a) 0
      have hzP : localVal z .pos = i := (hvF.keepsLocal (hw.spillRoom h.room).1 (by decide)).trans
        ((localVal_update_ne (hv.spillRoom h.room).1 (by decide)).trans hvPos)
      have hzKey : localVal z .key = maskedKey a (terms.drop (i+1))*a := writeProduct_dest (hw.spillRoom h.room).1
      have hdB : terms[i].1 ≤ B := (h.digits _ (List.getElem_mem hi)).le.trans h.radix_bound
      have hzR := localIndex_bounds (r := .rankBase) (v := .pos) (hz.spillRoom h.room)
        ((hz.keepsLocal hlo (by decide)).trans h.ranksReg) hzP (by omega) (by omega)
        ((upper hz _ (by omega)).trans hd.2.1) hdB
      let out := updateLocal z .key (maskedKey a (terms.drop i))
      have heO : HeapExec B (setLocal .key (getLocal .key .+. atIndex (getLocal .rankBase) (getLocal .pos))) z out 19 := by
        have hx : localVal z .key + (atIndex (getLocal .rankBase) (getLocal .pos)).eval z = maskedKey a (terms.drop i) := by
          rw [hzKey,hzR.2,hGoal]; ring
        apply exec_setLocal_at (hz.spillRoom h.room)
        · exact ⟨getLocal_bounds (hz.spillRoom h.room) (hzKey.trans_le hxB),hzR.1,hx.trans_le (hk i)⟩
        · decide
        · exact hx
      have hfO := hz.addLocal (v := .key) hlo (by decide) (maskedKey a (terms.drop i))
      have hOPos : localVal out .pos = i := (localVal_update_ne (hz.spillRoom h.room).1 (by decide)).trans hzP
      have hOK : localVal out .key = maskedKey a (terms.drop i) := localVal_update_self (hz.spillRoom h.room).1
      have hRun := heU.seq (heV.seq ((HeapExec.branch_true (no := HeapStmt.nop) hG (hE.2.trans_ne (by simp [bit,he]))
        (heW.seq (heZ.seq (heO.seq HeapExec.nop)))).seq HeapExec.nop))
      refine ⟨out, _, ?_, hRun, ⟨hfO, hOPos.trans_le hi.le, by rwa [hOPos]⟩, by omega⟩
      change 10+(14+(10+1+(8+(t+(19+0)))+1+0)) ≤ _
      omega
    · have hRun := heU.seq (heV.seq ((HeapExec.branch_false (yes := yes) hG (hE.2.trans (by simp [bit,he])) HeapExec.nop).seq HeapExec.nop))
      refine ⟨v, _, ?_, hRun, ⟨hv,hvPos.trans_le hi.le,?_⟩, by omega⟩
      · change 10+(14+(10+1+0+0)) ≤ _; omega
      · rw [hvPos,hvKey,maskedKey_drop terms hi,if_neg he]
  have ready (s) (hi : Inv s) : TestAllowed B s (getLocal .pos) :=
    ⟨getLocal_bounds (hi.1.spillRoom h.room) (hi.2.1.trans hlen), by decide⟩
  let u := updateLocal m .key 0
  have heU := exec_setLocal_bit (dest := .key) h.room (Nat.zero_le B)
  have hu := (Frame.refl m W).addLocal (v := .key) hlo (by decide) 0
  let v := updateLocal u .pos terms.length
  have heV := exec_setLocal_fromLocal (dest := .pos) (hu.spillRoom h.room)
    ((hu.keepsLocal hlo (v := .vertexCount) (by decide)).trans h.countReg) hlen
  have hv := hu.addLocal (v := .pos) hlo (by decide) terms.length
  have hvP : localVal v .pos = terms.length := localVal_update_self (hu.spillRoom h.room).1
  have hvK : localVal v .key = 0 := (localVal_update_ne (hu.spillRoom h.room).1 (by decide)).trans (localVal_update_self hlo)
  have hvInv : Inv v := ⟨hv, hvP.le, by rw [hvP,hvK]; simp [maskedKey,selectedDigits]⟩
  obtain ⟨out,t,ht,he,ho,hz⟩ := HeapSpec.loop Inv (fun s => localVal s .pos) ready hstep terms.length v ⟨hvInv,hvP.le⟩
  have hCoeff : 4+(29*a+104)+2 = 29*a+110 := by omega
  change t ≤ terms.length*(4+(29*a+104)+2)+4+1 at ht
  rw [hCoeff] at ht
  exact ⟨out,5+(8+(t+0)),by omega,heU.seq (heV.seq (he.seq HeapExec.nop)),
    by simpa only [show localVal out .pos = 0 from hz,List.drop_zero] using ho.2.2, ho.1⟩
private def maskWrites : List Local := [.scan,.valuePtr,.vertex,.pos]

private structure MaskInput (m : ℕ → ℕ) (B n mask idx ptr len : ℕ) (which : Local) (vertex : ℕ → ℕ) : Prop where
  room : SpillRoom B m
  nReg : m 16 = n
  maskReg : localVal m .maskBase = mask
  selected : localVal m which = idx
  other : which ∉ maskWrites
  maskLo : m 24+64 ≤ mask
  maskHi : mask+n ≤ B
  idxLo : 64 ≤ m 22+idx
  idxHi : m 22+idx < m 24
  pointer : m (m 22+idx) = ptr
  ptrLo : 64 ≤ ptr
  ptrHi : ptr+1+len ≤ m 24
  count : m ptr = len
  vertices : ∀ j < len, m (ptr+1+j) = vertex j ∧ vertex j < n

set_option maxHeartbeats 2000000 in
private theorem exec_bagMask {B n mask idx ptr len : ℕ} {m : ℕ → ℕ} {which : Local} {vertex : ℕ → ℕ}
    (h : MaskInput m B n mask idx ptr len which vertex) :
    ∃ out t, t ≤ 35*n+50*len+60 ∧ HeapExec B (bagMask (getLocal which)) m out t ∧
      (∀ v < n, out (mask+v) ≤ 1 ∧ (out (mask+v) = 1 ↔ ∃ j < len, vertex j = v)) ∧
      Frame m out (scratchWrites (m 24) maskWrites mask n) := by
  let W := scratchWrites (m 24) maskWrites mask n
  have hlo := h.room.1
  have hhi := h.room.2
  have hMl := h.maskLo
  have hMh := h.maskHi
  have hpH := h.ptrHi
  have hpL := h.ptrLo
  have hNB : n ≤ B := by omega
  have hLB : len ≤ B := by omega
  have hb1 : 1 ≤ B := by omega
  obtain ⟨s,ts,hts,heS, hsZero,_,hfS⟩ := exec_fillLocalArray .scan .maskBase (.reg 16) n mask 0
    h.room (by decide) h.maskReg hMl hMh (Nat.zero_le _) (by decide) (fun s hs => by
      have ht : s 16 = n := ((hs.scratchBelow (by omega)) 16 (by omega)).trans h.nReg
      exact ⟨⟨by decide,ht.trans_le hNB⟩,ht⟩)
  have hfS' : Frame m s W := hfS.mono (by
    rintro i (⟨v,hv,he⟩ | hi)
    · simp only [List.mem_singleton] at hv; subst v
      exact Or.inl ⟨.scan,by decide,he⟩
    · exact Or.inr hi)
  have below {s} (hf : Frame m s W) (i : ℕ) (hl : i < m 24) : s i = m i := hf.scratchBelow (by omega) _ (by omega)
  have h24 {s} (hf : Frame m s W) : s 24 = m 24 := below hf 24 (by omega)
  have room {s} (hf : Frame m s W) : SpillRoom B s := hf.scratchRoom h.room hMl
  have add {s} (hf : Frame m s W) (l : Local) (hl : l ∈ maskWrites) (x : ℕ) : Frame m (updateLocal s l x) W :=
    hf.addScratchLocal hlo (by omega) hl x
  have writeKeep {s} (hf : Frame m s W) (l : Local) (x j : ℕ) : updateLocal s l x (mask+j) = s (mask+j) :=
    updateLocal_apply_of_ne (by have := local_ctorIdx_lt l; have := h24 hf; omega)
  have hs22 : s 22 = m 22 := below hfS' 22 (by omega)
  have hIdxHi := h.idxHi
  have hsLookup := (below hfS' _ hIdxHi).trans h.pointer
  let u := updateLocal s .valuePtr ptr
  have heU : HeapExec B (setLocal .valuePtr (atIndex (.reg 22) (getLocal which))) s u 11 :=
    exec_setLocal_regIndex (room hfS') hs22 (by decide) ((hfS'.scratchLocal hlo hMl h.other).trans h.selected)
      hsLookup h.idxLo (by omega) (by omega)
  have hfU := add hfS' .valuePtr (by decide) ptr
  let v := updateLocal u .vertex len
  have huPtr : localVal u .valuePtr = ptr := localVal_update_self (room hfS').1
  have heV : HeapExec B (setLocal .vertex (.read (getLocal .valuePtr))) u v 9 :=
    exec_setLocal_indirect (room hfU) huPtr ((below hfU _ (by omega)).trans h.count) hpL (by omega) hLB
  have hfV := add hfU .vertex (by decide) len
  have hvPtr : localVal v .valuePtr = ptr := (localVal_update_ne (room hfU).1 (by decide)).trans huPtr
  let w := updateLocal v .valuePtr (ptr+1)
  have heW : HeapExec B (incLocal .valuePtr) v w 10 := by
    have e := incLocal_exec (v := .valuePtr) (room hfV) (by rw [hvPtr]; omega)
    rw [hvPtr] at e
    exact e
  have hfW := add hfV .valuePtr (by decide) (ptr+1)
  have hwPtr : localVal w .valuePtr = ptr+1 := localVal_update_self (room hfV).1
  have hwLen : localVal w .vertex = len := (localVal_update_ne (room hfV).1 (by decide)).trans (localVal_update_self (room hfU).1)
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .valuePtr = ptr+1 ∧ localVal s .vertex = len ∧
    ∀ p < n, s (mask+p) ≤ 1 ∧ (s (mask+p) = 1 ↔ ∃ i < j, vertex i = p)
  let index := atIndex (getLocal .valuePtr) (getLocal .pos)
  let body := setIndex (getLocal .maskBase) index (.lit 1)
  have keepInv {j s} (hs : Inv j s) (x : ℕ) : Inv j (updateLocal s .pos x) := by
    refine ⟨add hs.1 .pos (by decide) x,
      (localVal_update_ne (room hs.1).1 (by decide)).trans hs.2.1,
      (localVal_update_ne (room hs.1).1 (by decide)).trans hs.2.2.1, ?_⟩
    intro p hp
    rw [writeKeep hs.1 .pos x p]; exact hs.2.2.2 p hp
  have step : ∀ j < len, ∀ s, Inv j s → localVal s .pos = j →
      ∃ out t, t ≤ 17 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .pos = j := by
    intro j hj s hs hpos
    have hD := h.vertices j hj
    have hI := localIndex_bounds (room hs.1) hs.2.1 hpos (by omega) (by omega)
      ((below hs.1 _ (by omega)).trans hD.1) (by omega : vertex j ≤ B)
    have hMask := (hs.1.scratchLocal hlo hMl (v := .maskBase) (by decide)).trans h.maskReg
    let dest := getLocal .maskBase .+. index
    have haddr : dest.eval s = mask+vertex j := by change localVal s .maskBase+index.eval s = _; rw [hMask,hI.2]
    have hB : TestAllowed B s dest := by
      refine ⟨⟨getLocal_bounds (room hs.1) (hMask.trans_le (by omega)),hI.1,?_⟩,by decide⟩
      change dest.eval s ≤ B; rw [haddr]; omega
    have hLo : 64 ≤ dest.eval s := by rw [haddr]; omega
    let out := Function.update s (mask+vertex j) 1
    have hr := HeapExec.put (a := dest) (v := .lit 1) hB ⟨hb1,by decide⟩ hLo
    rw [haddr] at hr
    have hf := hs.1.addScratchIndex hD.2 1
    have keep (l : Local) : localVal out l = localVal s l := by
      have ho24 : out 24 = m 24 := h24 hf
      have hs24 : s 24 = m 24 := h24 hs.1
      unfold localVal; rw [ho24,hs24]
      exact Function.update_of_ne (by have := local_ctorIdx_lt l; omega) ..
    refine ⟨out, _, (show (17 : ℕ) ≤ 17 by decide), hr, ⟨hf,(keep _).trans hs.2.1,(keep _).trans hs.2.2.1,?_⟩,(keep _).trans hpos⟩
    intro p hp
    by_cases he : p=vertex j
    · subst p
      have hh : out (mask+vertex j) = 1 := Function.update_self ..
      rw [hh]; exact ⟨le_rfl, fun _ => ⟨j,by omega,rfl⟩,fun _ => rfl⟩
    · have hh : out (mask+p) = s (mask+p) := Function.update_of_ne (by omega) ..
      rw [hh]
      refine ⟨(hs.2.2.2 p hp).1, ?_⟩
      rw [(hs.2.2.2 p hp).2]
      constructor
      · rintro ⟨i, hi, he⟩; exact ⟨i,by omega,he⟩
      · rintro ⟨i, hi, hiV⟩
        exact ⟨i, by have hne : i ≠ j := fun e => he ((congrArg vertex e).symm.trans hiV |>.symm); omega, hiV⟩
  have hInit : Inv 0 w := by
    refine ⟨hfW,hwPtr,hwLen,fun p hp => ?_⟩
    have hh : w (mask+p) = 0 := (writeKeep hfV .valuePtr (ptr+1) p).trans ((writeKeep hfU .vertex len p).trans
      ((writeKeep hfS' .valuePtr ptr p).trans (hsZero p hp)))
    simp [hh]
  have run := exec_loopRange .pos (getLocal .vertex) body Inv hLB (by decide)
    (fun _ _ h => room h.1) (fun _ s hs => ⟨getLocal_bounds (room hs.1) (hs.2.2.1.trans_le hLB),hs.2.2.1⟩)
    (fun _ hs => keepInv hs 0) step (fun j _ _ hs _ => keepInv hs (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run w hInit
  have he' := heS.seq (heU.seq (heV.seq (heW.seq (he.seq HeapExec.nop))))
  refine ⟨out,_,?_,he',ho.2.2.2,ho.1⟩
  change ts ≤ n*(6+25)+6+6 at hts
  change t ≤ len*(9+17+10+2)+9+5+1 at ht
  change ts+(11+(9+(10+(t+0)))) ≤ _
  -- The fixed instruction overhead is independent of either loop length.
  omega
private def rowVertex {n : ℕ} (X : Finset (Fin n)) (j : ℕ) : ℕ := (verticesOf X).getD j 0
private def rowAllowed {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n)) (j : ℕ) : List ℕ :=
  if hj : j < X.card then colorsOf (L (X.orderIsoOfFin rfl ⟨j,hj⟩)) else []
private def rowAdj {n : ℕ} (G : GraphInput n) (X : Finset (Fin n)) (i j : ℕ) : ℕ :=
  if hi : i < X.card then if hj : j < X.card then
    if G.graph.Adj (X.orderIsoOfFin rfl ⟨i,hi⟩).val (X.orderIsoOfFin rfl ⟨j,hj⟩).val then 1 else 0
  else 0 else 0
private def rowColor {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n)) (ds : List ℕ) (j : ℕ) : ℕ :=
  (rowAllowed L X j).getD (ds.getD j 0) 0

private theorem ranksFit_iff {n k : ℕ} (L : Fin n → Finset (Fin k)) (X : Finset (Fin n)) (ds : List ℕ)
    (hlen : ds.length = X.card) : ranksFit X.card (fun j => ds.getD j 0) (rowAllowed L X) ↔ validDigits L X ds := by
  constructor
  · intro h
    exact ⟨hlen, fun i => by simpa [rowAllowed,i.isLt,colorsOf] using h i.val i.isLt⟩
  · intro h j hj
    simpa [rowAllowed,hj,colorsOf] using h.2 ⟨j,hj⟩

private theorem rowColor_state {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) (i : Fin X.card) :
    rowColor L X (stateDigits f) i.val = (f (X.orderIsoOfFin rfl i)).val.val := by
  let v := X.orderIsoOfFin rfl i
  let digit := ((L v).orderIsoOfFin rfl).symm (f v)
  have hd : (stateDigits f).getD i.val 0 = digit.val := by simp [stateDigits,v,digit,i.isLt]
  rw [rowColor,hd]
  have hl : rowAllowed L X i.val = colorsOf (L v) := by simp [rowAllowed,i.isLt,v]
  rw [hl]
  change (verticesOf (L v)).getD digit.val 0 = _
  rw [valuesOf_get, OrderIso.apply_symm_apply]

private theorem rowProper_iff {n k : ℕ} (G : GraphInput n) {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) : allPairsOK X.card X.card (rowColor L X (stateDigits f)) (rowAdj G X) ↔ locallyProper G f := by
  constructor
  · intro h v w he eq
    let i := (X.orderIsoOfFin rfl).symm v
    let j := (X.orderIsoOfFin rfl).symm w
    have ha := h i.val i.isLt j.val j.isLt
    have hi : X.orderIsoOfFin rfl i = v := OrderIso.apply_symm_apply ..
    have hj : X.orderIsoOfFin rfl j = w := OrderIso.apply_symm_apply ..
    rw [rowColor_state f i,rowColor_state f j,hi,hj] at ha
    have h1 : rowAdj G X i.val j.val = 1 := by
      simp only [rowAdj,dif_pos i.isLt,dif_pos j.isLt]
      change (if G.graph.Adj (X.orderIsoOfFin rfl i).val (X.orderIsoOfFin rfl j).val then 1 else 0) = 1
      rw [hi,hj,if_pos he]
    exact ha (by omega) (congrArg Fin.val eq)
  · intro h i hi j hj ha hsame
    let v := X.orderIsoOfFin rfl ⟨i,hi⟩
    let w := X.orderIsoOfFin rfl ⟨j,hj⟩
    have he : G.graph.Adj v.val w.val := by
      by_contra he
      apply ha
      rw [rowAdj, dif_pos hi, dif_pos hj]
      exact if_neg he
    have hv : rowColor L X (stateDigits f) i = (f v).val.val := rowColor_state f ⟨i,hi⟩
    have hw : rowColor L X (stateDigits f) j = (f w).val.val := rowColor_state f ⟨j,hj⟩
    exact h v w he (Fin.ext (hv.symm.trans (hsame.trans hw)))

private theorem initializedRow_iff {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k))
    (X : Finset (Fin n)) {a r : ℕ} (ha : 0 < a) (hr : r < a^X.card)
    (hL : ∀ v, (L v).card ≤ a) :
    let ds := enumeratedDigits a X.card r
    (ranksFit X.card (fun j => ds.getD j 0) (rowAllowed L X) ∧
      allPairsOK X.card X.card (rowColor L X ds) (rowAdj G X)) ↔
      ∃ f ∈ localTable G L X, stateAddress a f = r := by
  dsimp only
  let ds := enumeratedDigits a X.card r
  have dsSpec := enumeratedDigits_spec ha X.card r
  have dsVal : Nat.ofDigits a ds = r := dsSpec.2.2.trans (Nat.mod_eq_of_lt hr)
  constructor
  · rintro ⟨hfit,hproper⟩
    obtain ⟨f,hf⟩ := exists_stateDigits ((ranksFit_iff L X ds dsSpec.1).mp hfit)
    change allPairsOK X.card X.card (rowColor L X ds) (rowAdj G X) at hproper
    rw [← hf] at hproper
    refine ⟨f, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (rowProper_iff G f).mp hproper⟩
    · unfold stateAddress; rw [hf]; exact dsVal
  · rintro ⟨f,hproper,haddr⟩
    have hf : stateDigits f = ds := bounded_digits_injective ha _ _
      ((List.length_ofFn (f := fun i : Fin X.card => ((L (X.orderIsoOfFin rfl i)).orderIsoOfFin rfl).symm (f _) |>.val)).trans dsSpec.1.symm)
      (stateDigits_lt f (fun v _ => hL v)) dsSpec.2.1 (haddr.trans dsVal.symm)
    change ranksFit X.card (fun j => ds.getD j 0) (rowAllowed L X) ∧ allPairsOK X.card X.card (rowColor L X ds) (rowAdj G X)
    rw [← hf]
    exact ⟨(ranksFit_iff L X _ (by simp [stateDigits])).mpr (validDigits_stateDigits f),
      (rowProper_iff G f).mpr (Finset.mem_filter.mp hproper).2⟩
private def initValue {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (X : Finset (Fin n))
    (a r : ℕ) : Prop := ∃ f ∈ localTable G L X, stateAddress a f = r

private def initRowBody : HeapStmt := heapSequence [rankColors,
  .branch (getLocal .valid) edgesRespectColors .nop,
  setIndex (getLocal .tablePtr) (getLocal .row) (getLocal .valid), bumpRanks]

private def initRowLocals : List Local := (rankColorWrites ++ edgeWrites) ++ bumpWrites

private theorem Frame.extended {m s : ℕ → ℕ} {vs ws : List Local} {base len : ℕ}
    (h : Frame m s (localsWritten (m 24) vs)) (hv : ∀ v ∈ vs, v ∈ ws) :
    Frame m s (scratchWrites (m 24) ws base len) :=
  h.mono (by rintro i ⟨v,hm,he⟩; exact Or.inl ⟨v,hv v hm,he⟩)

private theorem Frame.memLocal {m s : ℕ → ℕ} {vs : List Local} {base len addr : ℕ}
    (h : Frame m s (scratchWrites (m 24) vs base len)) (hlo : m 24+64 ≤ addr)
    (hOut : ¬ onInterval base len addr) : s addr = m addr := by
  apply h
  rintro (⟨v, _, he⟩ | hi)
  · have := local_ctorIdx_lt v; omega
  · exact hOut hi

private structure RowInitInput {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (X : Finset (Fin n))
    (m : ℕ → ℕ) (B a r bp rp cp table : ℕ) : Prop where
  rank : RankColorInput m B X.card bp rp cp (rowVertex X) (fun j => (enumeratedDigits a X.card r).getD j 0) (rowAllowed L X)
  radix : m 19 = a
  positive : 0 < a
  radixBound : a ≤ B
  rowLt : r < a^X.card
  tableReg : localVal m .tablePtr = table
  tableLo : m 24+64 ≤ table
  tableHi : table+a^X.card ≤ rp
  rowReg : localVal m .row = r
  lists : ∀ v, (L v).card ≤ a
  graphReg : m 17 = 65
  nReg : m 16 = n
  graphEnd : 65+n*n ≤ m 24
  graph : ∀ i < X.card, ∀ j < X.card, m (65+n*rowVertex X i+rowVertex X j) = rowAdj G X i j

private def rowWrites (base rp cp len cell : ℕ) (i : ℕ) : Prop :=
  localsWritten base initRowLocals i ∨ onInterval rp len i ∨ onInterval cp len i ∨ i = cell

set_option maxHeartbeats 2400000 in
private theorem exec_initializeRow {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    {m : ℕ → ℕ} {B a r bp rp cp table : ℕ} (h : RowInitInput G L X m B a r bp rp cp table) :
    ∃ out t, t ≤ 400*(n+1)^2 ∧ HeapExec B initRowBody m out t ∧
      out (table+r) ≤ 1 ∧ (out (table+r) = 1 ↔ initValue G L X a r) ∧
      readSlice out rp (enumeratedDigits a X.card (r+1)) ∧ localVal out .row = r ∧
      Frame m out (rowWrites (m 24) rp cp X.card (table+r)) := by
  let N := X.card
  let ds := enumeratedDigits a N r
  let fit := ranksFit N (fun j => ds.getD j 0) (rowAllowed L X)
  let proper := allPairsOK N N (rowColor L X ds) (rowAdj G X)
  let W := rowWrites (m 24) rp cp N (table+r)
  have hR := h.rank
  have hlo := hR.room.1
  have hhi := hR.room.2
  have hTblLo := h.tableLo
  have hTblHi := h.tableHi
  have hRow := h.rowLt
  have hRp := hR.ranksHi
  have hCp := hR.colorsHi
  have hRlo := hR.ranksLo
  have hClo := hR.colorsLo
  have hBLo := hR.bagLo
  have hBHi := hR.bagHi
  have hGEnd := h.graphEnd
  have hn : N ≤ n := by simpa [N] using Finset.card_le_univ X
  have hNib : N ≤ B := by omega
  have h1 : 1 ≤ B := by omega
  have dsSpec : ds.length = N ∧ (∀ d ∈ ds, d < a) ∧ Nat.ofDigits a ds = r % (a^N) := enumeratedDigits_spec h.positive N r
  have hDsLen : ds.length = N := dsSpec.1
  have hrank j (hj : j < N) : m (rp+j) = ds.getD j 0 := (hR.rankData j hj).1
  have hVertex j (hj : j < N) : rowVertex X j < n := by
    let ii : Fin X.card := ⟨j,hj⟩
    have he : rowVertex X j = (X.orderIsoOfFin rfl ii).val.val := valuesOf_get X ii
    rw [he]; exact (X.orderIsoOfFin rfl ii).val.isLt
  have wLower (i : ℕ) (hi : W i) : m 24 ≤ i := by
    rcases hi with ⟨v, hv, he⟩ | ⟨he, _⟩ | ⟨he, _⟩ | he <;> omega
  have hFrame24 {s} (hf : Frame m s W) : s 24 = m 24 := (hf.mono wLower) 24 (by omega)
  have hFrameRoom {s} (hf : Frame m s W) : SpillRoom B s := (hf.mono wLower).spillRoomBelow hR.room
  have hFrameLocal {s} (hf : Frame m s W) (v : Local) (hv : v ∉ initRowLocals) : localVal s v = localVal m v := by
    have hs : s 24 = m 24 := hFrame24 hf
    unfold localVal
    rw [hs]
    apply hf
    rintro (⟨w, hw, he⟩ | ⟨he, _⟩ | ⟨he, _⟩ | he)
    · exact hv (local_ctorIdx_inj (Nat.add_left_cancel he) ▸ hw)
    all_goals have := local_ctorIdx_lt v; omega
  obtain ⟨s, ts, hts, heS, hsBit, hsFit, hsColors, hsF⟩ := exec_rankColors hR
  have hs24 : s 24 = m 24 := hsF.scratchBelow (by omega) 24 (by omega)
  have hsF' : Frame m s W := hsF.mono (by
    rintro i (⟨v, hv, he⟩ | hi)
    · exact Or.inl ⟨v,List.mem_append_left _ (List.mem_append_left _ hv),he⟩
    · exact Or.inr (Or.inr (Or.inl hi)))
  have hsR (j : ℕ) (hj : j < N) : s (rp+j) = ds.getD j 0 :=
    (hsF.memLocal (by omega) (by intro hf; have := hf.1; omega)).trans (hrank j hj)
  have hsRead : Frame m s (fun i => m 24 ≤ i) := hsF'.mono wLower
  have pass : ∃ u tu, tu ≤ N*(140+26*n+100*N)+26 ∧
      HeapExec B (.branch (getLocal .valid) edgesRespectColors .nop) s u tu ∧
      localVal u .valid ≤ 1 ∧ (localVal u .valid = 1 ↔ fit ∧ proper) ∧
      (∀ j < N, u (rp+j) = ds.getD j 0) ∧ Frame m u W := by
    have hguard : TestAllowed B s (getLocal .valid) := ⟨getLocal_bounds (hFrameRoom hsF') (hsBit.trans h1),by decide⟩
    by_cases hf : fit
    · have hb : localVal s .valid = 1 := hsFit.mpr hf
      have hSI : EdgeInput s B N bp cp 65 n (rowVertex X) (rowColor L X ds) (rowAdj G X) := by
        refine ⟨hFrameRoom hsF', hFrameLocal hsF' .vertexCount (by decide) |>.trans hR.countReg,
          (hFrameLocal hsF' .bagPtr (by decide)).trans hR.bagReg,
          (hFrameLocal hsF' .colorBase (by decide)).trans hR.colorBase, ?_, ?_, by decide,
          by rwa [hs24], hBLo, by rwa [hs24], by rwa [hs24], hCp, hsBit, ?_, ?_, ?_⟩
        · exact (hsRead 17 (by omega)).trans h.graphReg
        · exact (hsRead 16 (by omega)).trans h.nReg
        · intro j hj
          exact ⟨(hsRead _ (by omega)).trans (hR.bagData j hj).1, hVertex j hj⟩
        · intro j hj
          have he := hf j hj
          refine ⟨hsColors j hj he, ?_⟩
          obtain ⟨ptr, _, _, _, _, _, _, _, hbnd⟩ := hR.allowed j hj
          exact hbnd _ he
        · intro i hi j hj
          have hM : n*rowVertex X i+n ≤ n*n := by
            calc
              n*rowVertex X i+n = n*(rowVertex X i+1) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (hVertex i hi))
          have had : 65+n*rowVertex X i+rowVertex X j < m 24 := by have := hVertex j hj; omega
          refine ⟨(hsRead _ (by omega)).trans (h.graph i hi j hj), ?_⟩
          change rowAdj G X i j ≤ 1
          rw [rowAdj,dif_pos (show i < X.card from hi),dif_pos (show j < X.card from hj)]
          split
          · exact le_rfl
          · exact Nat.zero_le _
      obtain ⟨u, tu, htu, he, huBit, huProp, huF⟩ := exec_edgesRespectColors hSI
      have huu : Frame m u W := hsF'.trans (huF.mono (by
        rintro i ⟨v,hv,e⟩
        exact Or.inl ⟨v,List.mem_append_left _ (List.mem_append_right _ hv),e.trans (congrArg (·+v.ctorIdx) hs24)⟩))
      have he' := HeapExec.branch_true (no := HeapStmt.nop) hguard (show (getLocal .valid).eval s ≠ 0 from by simp [hb]) he
      refine ⟨u, _, ?_, he', huBit, ?_, fun j hj => ?_, huu⟩
      · change tu ≤ N*(140+26*n+100*N)+20 at htu
        change 4+1+tu+1 ≤ N*(140+26*n+100*N)+26
        omega
      · change (localVal u .valid = 1 ↔ fit ∧ proper)
        rw [huProp,hb]; simp [fit,hf,proper]
      · exact (huF _ (by rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega)).trans (hsR j hj)
    · have hb : localVal s .valid = 0 := by have := hsFit.not.mpr hf; omega
      have e : (getLocal .valid).eval s = 0 := hb
      exact ⟨s, 5, by omega, .branch_false hguard e HeapExec.nop, hsBit, by simp [hb,hf], hsR, hsF'⟩
  obtain ⟨u,tu,htu,heU,huBit,huProp,huRank,huF⟩ := pass
  have hu24 : u 24 = m 24 := hFrame24 huF
  let v := Function.update u (table+r) (localVal u .valid)
  have heV : HeapExec B (setIndex (getLocal .tablePtr) (getLocal .row) (getLocal .valid)) u v 14 :=
    exec_setIndex_local (hFrameRoom huF) ((hFrameLocal huF .tablePtr (by decide)).trans h.tableReg)
      ((hFrameLocal huF .row (by decide)).trans h.rowReg) (by omega) (by omega)
      (getLocal_bounds (hFrameRoom huF) (huBit.trans h1)) (by decide) rfl
  have hvF : Frame m v W := huF.trans (fun i hi => Function.update_of_ne (by
    intro hh; exact hi (Or.inr (Or.inr (Or.inr hh)))) ..)
  have hv24 : v 24 = m 24 := hFrame24 hvF
  have hv19 : v 19 = a := ((hvF.mono wLower) _ (by omega)).trans h.radix
  have hvDigits : readSlice v rp ds := by
    intro j hj
    have hj' : j < N := by rwa [dsSpec.1] at hj
    change Function.update u (table+r) (localVal u .valid) (rp+j) = _
    rw [Function.update_of_ne (by omega)]
    exact huRank j hj'
  obtain ⟨out,t,ht,he,ho,hoFrame⟩ := exec_bumpRanks ds v (hFrameRoom hvF) (by rwa [hv24])
    (by rw [dsSpec.1]; omega) h.positive h.radixBound hv19
    ((hFrameLocal hvF .rankBase (by decide)).trans hR.rankBase)
    (((hFrameLocal hvF .vertexCount (by decide)).trans hR.countReg).trans dsSpec.1.symm) hvDigits dsSpec.2.1
  have hExec := heS.seq (heU.seq (heV.seq (he.seq HeapExec.nop)))
  have hOFrame : Frame m out W := hvF.trans (hoFrame.mono (by
    rintro i (⟨w,hw,he⟩ | ⟨hl,hh⟩)
    · exact Or.inl ⟨w,List.mem_append_right _ hw,he.trans (congrArg (·+w.ctorIdx) hv24)⟩
    · exact Or.inr (Or.inl ⟨hl, by simpa only [hDsLen] using hh⟩)))
  have hout : out (table+r) = localVal u .valid := (hoFrame.memLocal (by omega) (by intro hh; have := hh.1; omega)).trans (Function.update_self ..)
  refine ⟨out, _, ?_, hExec, hout.trans_le huBit, ?_, ?_,
    (hFrameLocal hOFrame .row (by decide)).trans h.rowReg, hOFrame⟩
  · change ts+(tu+(14+(t+0))) ≤ _
    rw [dsSpec.1] at ht
    have hns : N*(140+26*n+100*N) ≤ n*(140+26*n+100*n) := by gcongr
    nlinarith only [hts,htu,ht,hn,hns]
  · rw [hout,huProp]
    exact initializedRow_iff G L X h.positive h.rowLt h.lists
  · change readSlice out rp (enumeratedDigits a N (r+1))
    rw [show enumeratedDigits a N (r+1) = nextDigits a ds from Function.iterate_succ_apply' ..]
    exact ho
private def acceptRows : HeapStmt := loopRange .row (getLocal .stateCount)
  (.branch (atIndex (getLocal .tablePtr) (getLocal .row)) (setLocal .answer (.lit 1)) .nop)

set_option maxHeartbeats 1000000 in
private theorem exec_acceptRows {B n ptr : ℕ} {m : ℕ → ℕ} (hr : SpillRoom B m)
    (hn : localVal m .stateCount = n) (hp : localVal m .tablePtr = ptr)
    (hlo : m 24+64 ≤ ptr) (hhi : ptr+n ≤ B) (hbit : localVal m .answer ≤ 1)
    (hrbit : ∀ j < n, m (ptr+j) ≤ 1) :
    ∃ out t, t ≤ 38*n+15 ∧ HeapExec B acceptRows m out t ∧ localVal out .answer ≤ 1 ∧
      (localVal out .answer = 1 ↔ localVal m .answer = 1 ∨ ∃ j < n, m (ptr+j) = 1) ∧
      Frame m out (localsWritten (m 24) [.row,.answer]) := by
  let W := localsWritten (m 24) [.row,.answer]
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ localVal s .answer ≤ 1 ∧
    (localVal s .answer = 1 ↔ localVal m .answer = 1 ∨ ∃ i < j, m (ptr+i) = 1)
  have hh := hr.1
  have hh' := hr.2
  have hb : 1 ≤ B := by omega
  have room {s} (h : Frame m s W) : SpillRoom B s := h.spillRoom hr
  have keep {j s} (h : Inv j s) (x : ℕ) : Inv j (updateLocal s .row x) := by
    refine ⟨h.1.addLocal hh (by decide) x, ?_⟩
    rw [localVal_update_ne (room h.1).1 (by decide : Local.answer ≠ Local.row)]
    exact h.2
  let body := HeapStmt.branch (atIndex (getLocal .tablePtr) (getLocal .row)) (setLocal .answer (.lit 1)) .nop
  have step : ∀ j < n, ∀ s, Inv j s → localVal s .row = j →
      ∃ out t, t ≤ 17 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .row = j := by
    intro j hj s hs hsR
    have hRead : s (ptr+j) = m (ptr+j) := by
      apply hs.1; rintro ⟨v, _, he⟩; have := local_ctorIdx_lt v; omega
    have hval := localIndex_bounds (r := .tablePtr) (v := .row) (room hs.1)
      ((hs.1.keepsLocal hh (by decide)).trans hp) hsR (by omega) (by omega) hRead ((hrbit j hj).trans hb)
    have test : TestAllowed B s (atIndex (getLocal .tablePtr) (getLocal .row)) := ⟨hval.1, by decide⟩
    by_cases h : m (ptr+j) = 0
    · have hEq : (∃ i < j, m (ptr+i) = 1) ↔ ∃ i < j+1, m (ptr+i) = 1 := by
        constructor
        · rintro ⟨i, hi, he⟩; exact ⟨i, by omega, he⟩
        · rintro ⟨i, hi, he⟩
          have hne : i ≠ j := by rintro rfl; omega
          exact ⟨i, by omega, he⟩
      exact ⟨s, _, by decide, .branch_false test (hval.2.trans h) .nop, ⟨hs.1, hs.2.1, hs.2.2.trans (or_congr_right hEq)⟩, hsR⟩
    · let u := updateLocal s .answer 1
      have hu := hs.1.addLocal (v := .answer) hh (by decide) 1
      have he := exec_setLocal_bit (dest := .answer) (room hs.1) hb
      have hNew : (∃ i < j+1, m (ptr+i) = 1) := ⟨j, by omega, by have := hrbit j hj; omega⟩
      have h1 : localVal u .answer = 1 := localVal_update_self (room hs.1).1
      refine ⟨u, _, by decide, .branch_true test (hval.2.trans_ne h) he, ⟨hu,h1.le,⟨fun _ => Or.inr hNew, fun _ => h1⟩⟩,
        (localVal_update_ne (room hs.1).1 (by decide)).trans hsR⟩
  have run := exec_loopRange .row (getLocal .stateCount) body Inv (by omega) (by decide)
    (fun _ _ h => room h.1) (fun _ _ h => by
      have he := (h.1.keepsLocal hh (v := .stateCount) (by decide)).trans hn
      exact ⟨getLocal_bounds (room h.1) (he.trans_le (by omega)),he⟩)
    (fun _ h => keep h 0) step (fun j _ _ h _ => keep h (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run m ⟨Frame.refl m W,hbit,by simp⟩
  change t ≤ n*(9+17+10+2)+9+5+1 at ht
  exact ⟨out,t,by omega,he,ho.2.1,ho.2.2,ho.1⟩

private theorem decoded_rowInitInput {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m out : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m out (fun j => m 24 ≤ j)) (i : Fin D.count) (ptr table a r : ℕ)
    (hA : ArraysAt (layoutPlan G L D) out)
    (hH : BagHeader (layoutPlan G L D) out i.val table ptr (verticesOf (D.bag i)))
    (ha : m 19 = a) (hr : r < a^(D.bag i).card) (hrow : localVal out .row = r)
    (hptr : localVal out .bagPtr = ptr+1) (hcard : localVal out .vertexCount = (D.bag i).card)
    (htab : localVal out .tablePtr = table)
    (hdigits : readSlice out (layoutPlan G L D).rank (enumeratedDigits a (D.bag i).card r)) :
    RowInitInput G L (D.bag i) out (programBound G L D) a r (ptr+1)
      (layoutPlan G L D).rank (layoutPlan G L D).color table := by
  let X := D.bag i
  let p := layoutPlan G L D
  let B := programBound G L D
  have hb := layoutPlan_stop G L D
  change p.stop ≤ B at hb
  have hfull := hb
  simp only [ArrayPlan.stop,ArrayPlan.mask,ArrayPlan.color,ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active] at hfull
  have hml : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have h24 : out 24 = m 24 := hf 24 (by omega)
  have h19 : out 19 = a := (hf 19 (by omega)).trans ha
  have h17 : out 17 = 65 := (hf 17 (by omega)).trans h.graphStart
  have h16 : out 16 = n := (hf 16 (by omega)).trans h.nReg
  have hDB := decoded_bounds h
  have haPos : 0 < a := by omega
  have haB : a ≤ B := by
    have hlen := inputLength_le (instanceWords G L D)
    have hmax := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    change 2 ^ inputCost (instanceWords G L D) ≤ B at hmax
    have hrad : a ≤ inputCost (instanceWords G L D)+1 := ha ▸ hDB.2.2.1
    exact hrad.trans ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hmax)
  have hFrame : out 24 = p.heap := hA.heap
  have hRoom : SpillRoom B out := ⟨by omega, by omega⟩
  have hV : p.vertices = n := rfl
  have hMax : X.card ≤ out 23 := by
    have h23 := hf 23 (by omega)
    rw [h23,hDB.2.2.2.2.1]
    exact le_maxBag _ i
  have hCap : a^X.card ≤ p.capacity := by
    rw [hH.cap,h19]
    exact Nat.pow_le_pow_right haPos hMax
  have hEnd : table+a^X.card ≤ p.msg := by
    have hi : i.val+1 ≤ p.bags := i.isLt
    have hp := Nat.mul_le_mul_left p.capacity hi
    simp only [Nat.mul_add,Nat.mul_one] at hp
    have ht : table = p.table+p.capacity*i.val := hH.index_eq
    simp only [ArrayPlan.msg]
    omega
  have hTC : table+a^X.card ≤ p.rank := by unfold ArrayPlan.rank; omega
  have hTabLo : out 24+64 ≤ table := by
    have hh : table = p.table+p.capacity*i.val := hH.index_eq
    simp only [ArrayPlan.table,ArrayPlan.active] at hh
    omega
  have hc : X.card ≤ n := by simpa using Finset.card_le_univ X
  have hpLo := hH.ptr_lo
  have hpHi : ptr+1+X.card ≤ out 24 := by simpa [verticesOf,hFrame] using hH.ptr_hi
  have hGraphEnd : 65+n*n ≤ m 24 := by
    have hh := decodedWords_end h
    have he := graphCode_length G
    unfold instanceWords at hh
    simp only [List.length_append] at hh
    omega
  have hRank : RankColorInput out B X.card (ptr+1) p.rank p.color (rowVertex X)
      (fun j => (enumeratedDigits a X.card r).getD j 0) (rowAllowed L X) := by
    refine ⟨hRoom,hcard,hptr,hA.rank,hA.color,?_,?_,?_,?_,by omega,hpHi,?_,?_,?_⟩
    · simp only [ArrayPlan.color,ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active]; omega
    · simp only [ArrayPlan.color,ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active]; omega
    · simp only [ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active]; omega
    · unfold ArrayPlan.color; omega
    · intro j hj
      have hj' : j < (verticesOf X).length := by simpa [verticesOf] using hj
      have e := hH.row j hj'
      have hjv := valuesOf_get X ⟨j,hj⟩
      have hi : rowVertex X j < n := hjv.trans_lt (X.orderIsoOfFin rfl ⟨j,hj⟩).val.isLt
      have hnB : n ≤ B := by omega
      exact ⟨e,hi.le.trans hnB⟩
    · intro j hj
      have hh := enumeratedDigits_spec haPos X.card r
      have hJ : j < (enumeratedDigits a X.card r).length := by rwa [hh.1]
      refine ⟨hdigits j hJ, ?_⟩
      rw [List.getD_eq_getElem _ _ hJ]
      exact (hh.2.1 _ (List.getElem_mem hJ)).le.trans haB
    · intro j hj
      let v := (X.orderIsoOfFin rfl ⟨j,hj⟩).val
      have e : rowVertex X j = v.val := valuesOf_get X ⟨j,hj⟩
      rw [e, rowAllowed, dif_pos hj]
      exact decoded_colors h v hf
  refine ⟨hRank,h19,haPos,haB,hr,htab,hTabLo,hTC,hrow,?_,h17,h16,hGraphEnd.trans_eq h24.symm,?_⟩
  · intro v; rw [← ha]; exact hDB.2.2.2.2.2 v
  · intro l hl j hj
    let u := (X.orderIsoOfFin rfl ⟨l,hl⟩).val
    let v := (X.orderIsoOfFin rfl ⟨j,hj⟩).val
    have hu : rowVertex X l = u.val := valuesOf_get X ⟨l,hl⟩
    have hv : rowVertex X j = v.val := valuesOf_get X ⟨j,hj⟩
    rw [hu,hv,rowAdj,dif_pos hl,dif_pos hj]
    exact decoded_graph_bit h u v hf
private theorem ArraysAt.transport {p : ArrayPlan} {m s : ℕ → ℕ} (h : ArraysAt p m)
    (hreg : ∀ i < 25, s i = m i)
    (hlocal : ∀ v ∈ [Local.capacity,.activeBase,.bagTable,.messageBase,.rankBase,.colorBase,.maskBase],
      localVal s v = localVal m v) : ArraysAt p s :=
  ⟨(hreg 24 (by decide)).trans h.heap, (hreg 16 (by decide)).trans h.nReg, (hreg 20 (by decide)).trans h.bReg,
    (hlocal .capacity (by decide)).trans h.cap, (hlocal .activeBase (by decide)).trans h.active,
    (hlocal .bagTable (by decide)).trans h.table, (hlocal .messageBase (by decide)).trans h.msg,
    (hlocal .rankBase (by decide)).trans h.rank, (hlocal .colorBase (by decide)).trans h.color,
    (hlocal .maskBase (by decide)).trans h.mask⟩

private theorem BagHeader.transport {p : ArrayPlan} {m s : ℕ → ℕ} {bag ptr table : ℕ} {vs : List ℕ}
    (h : BagHeader p m bag table ptr vs) (hf : Frame m s (fun i => m 24 ≤ i))
    (hheap : m 24 = p.heap) (hlo : 64 ≤ m 24) (hbag : localVal s .bag = bag) : BagHeader p s bag table ptr vs := by
  have h22 := hf 22 (by omega)
  have h19 := hf 19 (by omega)
  have h23 := hf 23 (by omega)
  have hph := h.ptr_hi
  have hlh := h.lookup_hi
  refine ⟨hbag,h.bag_lt,?_,by rw [h22]; exact h.lookup_lo,by rw [h22]; exact h.lookup_hi,h.ptr_lo,h.ptr_hi,?_,?_,h.len_le,
    by rw [h23]; exact h.max_le,by rw [h19]; exact h.radix_pos,by rw [h19,h23]; exact h.cap,h.index_eq⟩
  · rw [h22, hf _ (by omega)]; exact h.lookup
  · exact (hf ptr (by omega)).trans h.count
  · exact readSlice_of_frame h.row hf (by omega)

private def initRowsWrites (heap rp cp len table count i : ℕ) : Prop :=
  localsWritten heap (.row :: initRowLocals) i ∨ onInterval rp len i ∨ onInterval cp len i ∨ onInterval table count i

set_option maxHeartbeats 2000000 in
private theorem exec_initPreparedRows {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) (i : Fin D.count) (ptr table : ℕ)
    (hA : ArraysAt (layoutPlan G L D) start)
    (hH : BagHeader (layoutPlan G L D) start i.val table ptr (verticesOf (D.bag i)))
    (hB : BagPrepared (layoutPlan G L D) start table ptr (verticesOf (D.bag i))) :
    let p := layoutPlan G L D
    let a := m 19
    let N := (D.bag i).card
    ∃ out t, t ≤ a^N*(400*(n+1)^2+21)+15 ∧
      HeapExec (programBound G L D) (loopRange .row (getLocal .stateCount) initRowBody) start out t ∧
      (∀ r < a^N, out (table+r) ≤ 1 ∧ (out (table+r) = 1 ↔ initValue G L (D.bag i) a r)) ∧
      Frame start out (initRowsWrites (start 24) p.rank p.color N table (a^N)) := by
  let p := layoutPlan G L D
  let B := programBound G L D
  let a := m 19
  let N := (D.bag i).card
  let C := a^N
  let W := initRowsWrites (start 24) p.rank p.color N table C
  change ∃ out t, t ≤ C*(400*(n+1)^2+21)+15 ∧ HeapExec B (loopRange .row (getLocal .stateCount) initRowBody) start out t ∧
    (∀ r < C, out (table+r) ≤ 1 ∧ (out (table+r) = 1 ↔ initValue G L (D.bag i) a r)) ∧ Frame start out W
  have hp := layoutPlan_stop G L D
  change p.stop ≤ B at hp
  have hp' := hp
  simp only [ArrayPlan.stop,ArrayPlan.mask,ArrayPlan.color,ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active] at hp'
  have hAH : start 24 = p.heap := hA.heap
  have hM : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have h24 : start 24 = m 24 := hf 24 (by omega)
  have h19 : start 19 = a := hf 19 (by omega)
  have hS : 64 ≤ start 24 := by omega
  have hNE : N ≤ p.vertices := by simpa [p,layoutPlan,N] using Finset.card_le_univ (D.bag i)
  have hRP : start 24+64 ≤ p.rank := by simp only [ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active]; omega
  have hRC : p.rank+N ≤ p.color := by unfold ArrayPlan.color; omega
  have hCP : start 24+64 ≤ p.color := by omega
  have hTLo : start 24+64 ≤ table := by
    have ht : table = p.table+p.capacity*i.val := hH.index_eq
    simp only [ArrayPlan.table,ArrayPlan.active] at ht
    omega
  have hCard : (verticesOf (D.bag i)).length = N := by simp [verticesOf,N]
  have hC : C ≤ p.capacity := by
    have hle := Nat.pow_le_pow_right hH.radix_pos hH.max_le
    rw [← hH.cap,h19,hCard] at hle
    exact hle
  have hTEnd : table+C ≤ p.rank := by
    have hi : i.val+1 ≤ p.bags := i.isLt
    have hp := Nat.mul_le_mul_left p.capacity hi
    simp only [Nat.mul_add,Nat.mul_one] at hp
    have ht : table = p.table+p.capacity*i.val := hH.index_eq
    simp only [ArrayPlan.rank,ArrayPlan.msg]
    omega
  have hCB : C ≤ B := by omega
  have hr : SpillRoom B start := ⟨hS,by omega⟩
  have hState : localVal start .stateCount = C := by rw [hB.stateCount,hCard,h19]
  have hKeepReg {s} (hs : Frame start s W) : Frame start s (fun i => start 24 ≤ i) := by
    apply hs.mono
    rintro i (⟨v, hv, he⟩ | ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩) <;> omega
  have room {s} (hs : Frame start s W) : SpillRoom B s := (hKeepReg hs).spillRoomBelow hr
  have keep {s} (hs : Frame start s W) (v : Local) (hv : v ∉ .row :: initRowLocals) : localVal s v = localVal start v := by
    have hz := hKeepReg hs 24 (by omega)
    unfold localVal; rw [hz]; apply hs
    rintro (⟨w, hw, he⟩ | ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩)
    · exact hv (local_ctorIdx_inj (Nat.add_left_cancel he) ▸ hw)
    all_goals have := local_ctorIdx_lt v; omega
  let Inv (r : ℕ) (s : ℕ → ℕ) : Prop := Frame start s W ∧ readSlice s p.rank (enumeratedDigits a N r) ∧
    ∀ j < r, s (table+j) ≤ 1 ∧ (s (table+j) = 1 ↔ initValue G L (D.bag i) a j)
  have setRow {s r} (hs : Inv r s) (x : ℕ) : Inv r (updateLocal s .row x) := by
    have hS24 := hKeepReg hs.1 24 (by omega)
    have update := updateLocal_frame s .row x
    rw [hS24] at update
    have hW : Frame s (updateLocal s .row x) W := update.mono (by
      rintro i ⟨v,hv,he⟩
      simp only [List.mem_singleton] at hv; subst v; exact Or.inl ⟨.row,by decide,he⟩)
    refine ⟨hs.1.trans hW,fun j hj => ?_, fun j hj => ?_⟩
    · rw [update _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)]; exact hs.2.1 j hj
    · rw [update _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)]; exact hs.2.2 j hj
  have step : ∀ r < C, ∀ s, Inv r s → localVal s .row = r →
      ∃ out t, t ≤ 400*(n+1)^2 ∧ HeapExec B initRowBody s out t ∧ Inv (r+1) out ∧ localVal out .row = r := by
    intro r hR s hs hsR
    have kl (v : Local) (hv : v ∈ [Local.capacity,.activeBase,.bagTable,.messageBase,.rankBase,.colorBase,.maskBase]) :
      localVal s v = localVal start v := by
      apply keep hs.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hReg (j : ℕ) (hj : j < 25) : s j = start j := hKeepReg hs.1 _ (by omega)
    have hsA := hA.transport hReg kl
    have hsH := hH.transport (hKeepReg hs.1) hA.heap hS ((keep hs.1 .bag (by decide)).trans hH.selected)
    have hInitialFrame := hf.chainBelow hM (hKeepReg hs.1)
    have hRInput := decoded_rowInitInput h hInitialFrame i ptr table a r hsA hsH rfl hR hsR
      ((keep hs.1 .bagPtr (by decide)).trans hB.bagPtr)
      ((keep hs.1 .vertexCount (by decide)).trans (hB.count.trans hCard))
      ((keep hs.1 .tablePtr (by decide)).trans hB.tablePtr) hs.2.1
    obtain ⟨out,t,ht,he,hBit,hTruth,hDigits,hRow,hfRow⟩ := exec_initializeRow hRInput
    have hs24 := hReg 24 (by decide)
    have outF : Frame start out W := hs.1.trans (hfRow.mono (by
      rintro j (⟨v, hv, he⟩ | hr | hc | he)
      · exact Or.inl ⟨v,List.mem_cons_of_mem _ hv,he.trans (congrArg (·+v.ctorIdx) hs24)⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr (by unfold onInterval; omega)))))
    refine ⟨out,t,ht,he,⟨outF,hDigits,?_⟩,hRow⟩
    intro j hj
    by_cases he : j = r
    · subst j; exact ⟨hBit,hTruth⟩
    · rw [hfRow _ (by
        have hJ : j < C := by omega
        have hT : table+j < p.rank := by omega
        change ¬ rowWrites (s 24) p.rank p.color N (table+r) (table+j)
        rw [hs24]
        rintro (⟨v, _, he⟩ | hR | hC | he')
        · have := local_ctorIdx_lt v; omega
        · exact (not_le_of_gt hT) hR.1
        · have := hC.1; omega
        · exact he (Nat.add_left_cancel he'))]
      exact hs.2.2 j (by omega)
  have hInit : Inv 0 start := by
    refine ⟨Frame.refl start W, ?_, by omega⟩
    intro j hj
    change j < (List.replicate N 0).length at hj
    simpa [enumeratedDigits, hCard, List.getD_replicate] using hB.ranks j (by simpa [hCard] using hj)
  have run := exec_loopRange .row (getLocal .stateCount) initRowBody Inv hCB (by decide)
    (fun _ _ hs => room hs.1) (fun _ s hs => by
      have hsEq := (keep hs.1 .stateCount (by decide)).trans hState
      exact ⟨getLocal_bounds (room hs.1) (hsEq.trans_le hCB),hsEq⟩)
    (fun _ hs => setRow hs 0) step (fun j _ _ hs _ => setRow hs (j+1))
  obtain ⟨out,t,ht,he,hO,_⟩ := run start hInit
  change t ≤ C*(9+400*(n+1)^2+10+2)+9+5+1 at ht
  rw [show 9+400*(n+1)^2+10+2 = 400*(n+1)^2+21 by omega] at ht
  exact ⟨out,t, by omega,he,hO.2.2,hO.1⟩

private theorem feasibleTable_single_scan {b n k : ℕ} {T : SimpleGraph (Fin b)}
    {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)} {S : Finset (Fin b)}
    (hS : S.card ≤ 1) (hN : S.Nonempty) (P : ∀ i, Finset (BagState L (X i))) :
    feasibleTable (T := T) S P ↔ ∃ i ∈ S, (P i).Nonempty := by
  constructor
  · rintro ⟨f,hf,_⟩
    obtain ⟨i,hi⟩ := hN
    exact ⟨i,hi,f i hi,hf i hi⟩
  · rintro ⟨i,hi,hP⟩
    have hn : ∀ j ∈ S, (P j).Nonempty := fun j hj => (Finset.card_le_one.mp hS i hi j hj) ▸ hP
    classical
    choose f hf using hn
    exact ⟨f,hf,fun l hl r hr he => (he.ne (Finset.card_le_one.mp hS l hl r hr)).elim⟩

private def planBagTable (p : ArrayPlan) (i : ℕ) : ℕ := p.table+p.capacity*i

private structure DPStored {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} (p : ArrayPlan) (a : ℕ) (m : ℕ → ℕ) (S : Finset (Fin D.count))
    (P : ∀ i, Finset (BagState L (D.bag i))) : Prop where
  arrays : ArraysAt p m
  remaining : localVal m .remaining = S.card
  active : ∀ i : Fin D.count, m (p.active+i.val) = if i ∈ S then 1 else 0
  tables : ∀ i ∈ S, ∀ r < a^(D.bag i).card,
    m (planBagTable p i.val+r) ≤ 1 ∧ (m (planBagTable p i.val+r) = 1 ↔ ∃ f ∈ P i, stateAddress a f = r)
  tree : (D.tree.graph.induce (S : Set (Fin D.count))).IsTree
  feasibility : feasibleTable (T := D.tree.graph) S P ↔ listColorable G L
private theorem sort_inter_filter {n : ℕ} (X Y : Finset (Fin n)) :
    (X ∩ Y).sort (· ≤ ·) = (X.sort (· ≤ ·)).filter (fun v => v ∈ Y) := by
  let l := (X.sort (· ≤ ·)).filter (fun v => v ∈ Y)
  have he : l.toFinset = X ∩ Y := by
    ext v
    simp [l]
  have hn : l.Nodup := (X.sort_nodup (· ≤ ·)).filter _
  have hs : l.Pairwise (· ≤ ·) := (X.pairwise_sort (· ≤ ·)).filter _
  rw [← he]
  exact (List.toFinset_sort (r := (· ≤ ·)) hn).mpr hs

private def rankAtVertex {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (f : BagState L X) (v : Fin n) : ℕ :=
  if hv : v ∈ X then ((L v).orderIsoOfFin rfl).symm (f ⟨v,hv⟩) |>.val else 0

private theorem sortedRanks {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)} (f : BagState L X) :
    stateDigits f = (X.sort (· ≤ ·)).map (rankAtVertex f) := by
  apply List.ext_getElem
  · simp [stateDigits]
  · intro i hi hj
    let j : Fin X.card := ⟨i, by simpa [stateDigits] using hi⟩
    let v := X.orderIsoOfFin rfl j
    have hv : ((X.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact j.isLt)) = v.val := by
      exact (Finset.orderEmbOfFin_apply X rfl j).symm
    simp only [stateDigits,List.getElem_ofFn,List.getElem_map]
    change (((L v).orderIsoOfFin rfl).symm (f v)).val = rankAtVertex f ((X.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact j.isLt))
    rw [hv]
    simp [rankAtVertex,v.property]

private theorem rankAtVertex_restrict {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Z : Finset (Fin n)}
    (f : BagState L X) (hZX : Z ⊆ X) {v : Fin n} (hv : v ∈ Z) :
    rankAtVertex (restrictState hZX f) v = rankAtVertex f v := by
  simp [rankAtVertex,hv,hZX hv,restrictState]

private def maskTerms {n : ℕ} (X Y : Finset (Fin n)) (ds : List ℕ) : List (ℕ × Bool) :=
  List.ofFn fun j : Fin X.card => (ds.getD j.val 0, decide ((X.orderIsoOfFin rfl j).val ∈ Y))

private theorem maskTerms_getD {n : ℕ} (X Y : Finset (Fin n)) (ds : List ℕ) (j : Fin X.card) :
    (maskTerms X Y ds).getD j.val (0,false) = (ds.getD j.val 0, decide ((X.orderIsoOfFin rfl j).val ∈ Y)) := by
  have hj : j.val < (maskTerms X Y ds).length := by rw [maskTerms,List.length_ofFn]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  simp only [maskTerms,List.getElem_ofFn]

private theorem maskTerms_valid {n a : ℕ} (X Y : Finset (Fin n)) {ds : List ℕ}
    (hl : ds.length = X.card) (hv : ∀ d ∈ ds, d < a) : ∀ t ∈ maskTerms X Y ds, t.1 < a := by
  intro t ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  have hj : j.val < ds.length := by rw [hl]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  exact hv _ (List.getElem_mem hj)

private theorem selectSorted {n : ℕ} (X Y : Finset (Fin n)) (rank : Fin n → ℕ) :
    selectedDigits ((X.sort (· ≤ ·)).map fun v => (rank v, decide (v ∈ Y))) =
      ((X.sort (· ≤ ·)).filter (fun v => v ∈ Y)).map rank := by
  generalize X.sort (· ≤ ·) = xs
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v ∈ Y <;> simp [selectedDigits,h] at ih ⊢ <;> simp [ih]

private theorem maskTerms_state {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    (f : BagState L X) : selectedDigits (maskTerms X Y (stateDigits f)) =
      stateDigits (restrictState (X := X ∩ Y) Finset.inter_subset_left f) := by
  have he : maskTerms X Y (stateDigits f) = (X.sort (· ≤ ·)).map fun v => (rankAtVertex f v, decide (v ∈ Y)) := by
    apply List.ext_getElem
    · simp [maskTerms]
    · intro i hi hI
      let j : Fin X.card := ⟨i,by simpa [maskTerms] using hi⟩
      let v := X.orderIsoOfFin rfl j
      have hv : ((X.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact j.isLt)) = v.val := (Finset.orderEmbOfFin_apply X rfl j).symm
      have hs : (stateDigits f).getD i 0 = rankAtVertex f v.val := by
        have hh : i < (stateDigits f).length := by rw [stateDigits, List.length_ofFn]; exact j.isLt
        rw [List.getD_eq_getElem _ _ hh]
        simp only [stateDigits, List.getElem_ofFn]
        change (((L v).orderIsoOfFin rfl).symm (f v)).val = rankAtVertex f v.val
        rw [rankAtVertex, dif_pos v.prop]
      simp only [maskTerms,List.getElem_ofFn,List.getElem_map]
      change ((stateDigits f).getD i 0,decide (v.val ∈ Y)) = (_, _)
      simp only [hs,hv]
  rw [he, selectSorted, ← sort_inter_filter, sortedRanks]
  apply List.map_congr_left
  intro v hv
  exact (rankAtVertex_restrict f Finset.inter_subset_left ((Finset.mem_sort _).mp hv)).symm

private theorem maskedKey_stateAddress {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    (a : ℕ) (f : BagState L X) : maskedKey a (maskTerms X Y (stateDigits f)) =
      stateAddress a (restrictState (X := X ∩ Y) Finset.inter_subset_left f) := by
  unfold maskedKey stateAddress
  rw [maskTerms_state]

private theorem separatorKey_match {n k : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    {a : ℕ} (ha : 1 ≤ a) (hb : ∀ v, (L v).card ≤ a) (f : BagState L X) (g : BagState L Y) :
    maskedKey a (maskTerms X Y (stateDigits f)) = maskedKey a (maskTerms Y X (stateDigits g)) ↔ agree f g := by
  rw [maskedKey_stateAddress,maskedKey_stateAddress,agree_iff_restrict]
  have gEq : stateAddress a (restrictState (X := Y ∩ X) Finset.inter_subset_left g) =
      stateAddress a (restrictState (X := X ∩ Y) Finset.inter_subset_right g) := by
    unfold stateAddress
    rw [sortedRanks,sortedRanks]
    have hsort : (Y ∩ X).sort (· ≤ ·) = (X ∩ Y).sort (· ≤ ·) := by rw [Finset.inter_comm]
    rw [hsort]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hv' : v ∈ X ∩ Y := (Finset.mem_sort _).mp hv
    rw [rankAtVertex_restrict g Finset.inter_subset_left (by rwa [Finset.inter_comm]),
      rankAtVertex_restrict g Finset.inter_subset_right hv']
  rw [gEq]
  exact (stateAddress_injective ha (fun v _ => hb v)).eq_iff
private def scanNeighborGuard : AddrExpr :=
  (atIndex (getLocal .activeBase) (getLocal .scan) .+. atIndex (getLocal .shift) (getLocal .scan)) .-. .lit 1

private def scanNeighbors : HeapStmt := loopRange .scan (.reg 20) <|
  .branch scanNeighborGuard (.seq (incLocal .neighborCount) (setLocal .matched (getLocal .scan))) .nop

private def scannedNeighbors (joined : ℕ → Prop) [DecidablePred joined] (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter joined

private theorem scannedNeighbors_succ (joined : ℕ → Prop) [DecidablePred joined] (j : ℕ) :
    scannedNeighbors joined (j+1) = if joined j then insert j (scannedNeighbors joined j) else scannedNeighbors joined j := by
  rw [scannedNeighbors,Finset.range_add_one,Finset.filter_insert]
  rfl

private structure ScanNeighborInput (m : ℕ → ℕ) (B size active adj : ℕ) (activeBit adjBit : ℕ → ℕ) : Prop where
  room : SpillRoom B m
  sizeReg : m 20 = size
  activeReg : localVal m .activeBase = active
  adjReg : localVal m .shift = adj
  activeLo : m 24+64 ≤ active
  activeHi : active+size ≤ B
  adjLo : 64 ≤ adj
  adjHi : adj+size ≤ m 24
  activeData : ∀ j < size, m (active+j) = activeBit j ∧ activeBit j ≤ 1
  adjData : ∀ j < size, m (adj+j) = adjBit j ∧ adjBit j ≤ 1
  init : localVal m .neighborCount = 0

private def neighborScanWrites : List Local := [.scan,.matched,.neighborCount]

set_option maxHeartbeats 2000000 in
private theorem exec_scanNeighbors {B size active adj : ℕ} {m : ℕ → ℕ} {activeBit adjBit : ℕ → ℕ}
    (h : ScanNeighborInput m B size active adj activeBit adjBit) :
    let joined := fun j => activeBit j = 1 ∧ adjBit j = 1
    ∃ out t, t ≤ 65*size+15 ∧ HeapExec B scanNeighbors m out t ∧
      localVal out .neighborCount = (scannedNeighbors joined size).card ∧
      ((scannedNeighbors joined size).Nonempty → localVal out .matched ∈ scannedNeighbors joined size) ∧
      Frame m out (localsWritten (m 24) neighborScanWrites) := by
  let W := localsWritten (m 24) neighborScanWrites
  let joined := fun j => activeBit j = 1 ∧ adjBit j = 1
  have hAL := h.activeLo
  have hAH := h.activeHi
  have hTL := h.adjLo
  have hTH := h.adjHi
  have hr := h.room.1
  have hrB := h.room.2
  have hsize : size ≤ B := by omega
  have hOne : 1 ≤ B := by omega
  have hTwo : 2 ≤ B := by omega
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧
    localVal s .neighborCount = (scannedNeighbors joined j).card ∧
    ((scannedNeighbors joined j).Nonempty → localVal s .matched ∈ scannedNeighbors joined j)
  have card_le (j : ℕ) : (scannedNeighbors joined j).card ≤ j :=
    (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_range j)
  have keep {j s} (hs : Inv j s) (x : ℕ) : Inv j (updateLocal s .scan x) := by
    refine ⟨hs.1.addLocal hr (by decide) x, ?_, ?_⟩
    · rw [localVal_update_ne (hs.1.spillRoom h.room).1 (by decide : Local.neighborCount ≠ Local.scan)]; exact hs.2.1
    · rw [localVal_update_ne (hs.1.spillRoom h.room).1 (by decide : Local.matched ≠ Local.scan)]; exact hs.2.2
  let body := HeapStmt.branch scanNeighborGuard (.seq (incLocal .neighborCount) (setLocal .matched (getLocal .scan))) .nop
  have step : ∀ j < size, ∀ s, Inv j s → localVal s .scan = j →
      ∃ out t, t ≤ 45 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .scan = j := by
    intro j hj s hs hJ
    have room := hs.1.spillRoom h.room
    have ha := h.activeData j hj
    have hb := h.adjData j hj
    have hAD : s (active+j) = activeBit j := (hs.1 _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)).trans ha.1
    have hTD : s (adj+j) = adjBit j := (hs.1.belowLocal _ (by omega)).trans hb.1
    have hAp := localIndex_bounds (r := .activeBase) (v := .scan) room ((hs.1.keepsLocal hr (by decide)).trans h.activeReg)
      hJ (by omega) (by omega) hAD (ha.2.trans hOne)
    have hTp := localIndex_bounds (r := .shift) (v := .scan) room ((hs.1.keepsLocal hr (by decide)).trans h.adjReg)
      hJ (by omega) (by omega) hTD (hb.2.trans hOne)
    have hG : TestAllowed B s scanNeighborGuard := by
      refine ⟨⟨⟨hAp.1,hTp.1,?_⟩,hOne⟩,by decide⟩
      rw [hAp.2,hTp.2]; omega
    have hVal : scanNeighborGuard.eval s = activeBit j+adjBit j-1 := by
      change (atIndex (getLocal .activeBase) (getLocal .scan)).eval s+(atIndex (getLocal .shift) (getLocal .scan)).eval s-1 = _
      rw [hAp.2,hTp.2]
    by_cases hP : joined j
    · have hc : localVal s .neighborCount+1 ≤ B := by have := card_le j; have := hs.2.1; omega
      let u := updateLocal s .neighborCount (localVal s .neighborCount+1)
      let out := updateLocal u .matched j
      have heU : HeapExec B (incLocal .neighborCount) s u 10 := incLocal_exec room hc
      have hu := hs.1.addLocal (v := .neighborCount) hr (by decide) (localVal s .neighborCount+1)
      have huJ : localVal u .scan = j := (localVal_update_ne room.1 (by decide)).trans hJ
      have heO : HeapExec B (setLocal .matched (getLocal .scan)) u out 8 :=
        exec_setLocal_fromLocal (hu.spillRoom h.room) huJ (by omega)
      have ho := hu.addLocal (v := .matched) hr (by decide) j
      have hNZ : scanNeighborGuard.eval s ≠ 0 := by
        change activeBit j = 1 ∧ adjBit j = 1 at hP
        rw [hVal,hP.1,hP.2]; decide
      have hNew := scannedNeighbors_succ joined j
      rw [if_pos hP] at hNew
      have hJnot : j ∉ scannedNeighbors joined j := by simp [scannedNeighbors]
      refine ⟨out,_,?_,.branch_true hG hNZ (heU.seq heO),⟨ho,?_,?_⟩,
        (localVal_update_ne (hu.spillRoom h.room).1 (by decide)).trans huJ⟩
      · decide
      · rw [hNew,Finset.card_insert_of_notMem hJnot,← hs.2.1]
        exact (localVal_update_ne (hu.spillRoom h.room).1 (by decide)).trans (localVal_update_self room.1)
      · rw [hNew,localVal_update_self (hu.spillRoom h.room).1]; simp
    · have hZ : scanNeighborGuard.eval s = 0 := by
        change ¬ (activeBit j = 1 ∧ adjBit j = 1) at hP
        rw [hVal]; omega
      have hNew := scannedNeighbors_succ joined j
      rw [if_neg hP] at hNew
      exact ⟨s,_,by decide,.branch_false hG hZ .nop,⟨hs.1,hNew.symm ▸ hs.2.1,hNew.symm ▸ hs.2.2⟩,hJ⟩
  have run := exec_loopRange .scan (.reg 20) body Inv hsize (by decide)
    (fun _ _ hs => hs.1.spillRoom h.room) (fun _ s hs => by
      have e := (hs.1.belowLocal 20 (by omega)).trans h.sizeReg
      exact ⟨⟨by decide,e.trans_le hsize⟩,e⟩)
    (fun _ h => keep h 0) step (fun j _ _ hs _ => keep hs (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run m ⟨Frame.refl m W, by simpa [scannedNeighbors] using h.init, by simp [scannedNeighbors]⟩
  change t ≤ size*(6+45+10+2)+6+5+1 at ht
  exact ⟨out,t,by omega,he,ho.2.1,ho.2.2,ho.1⟩
private def initOneLocal : List Local := prepareWrites ++ (.row :: initRowLocals)

private theorem Frame.byLocalZones {m s : ℕ → ℕ} {vs : List Local} {Q : ℕ → Prop} {v : Local}
    (h : Frame m s (fun i => localsWritten (m 24) vs i ∨ Q i))
    (h24 : s 24 = m 24) (hv : v ∉ vs) (hz : ¬ Q (m 24+v.ctorIdx)) : localVal s v = localVal m v := by
  unfold localVal
  rw [h24]
  apply h
  rintro (⟨w, hw, he⟩ | hn)
  · exact hv (local_ctorIdx_inj (Nat.add_left_cancel he) ▸ hw)
  · exact hz hn

private theorem mem_stableTables {p : ArrayPlan} {i j r : ℕ}
    (hi : i < p.bags) (hj : j < p.bags) (hne : j ≠ i) (hr : r < p.capacity) :
    ¬ onInterval (planBagTable p i) p.capacity (planBagTable p j+r) := by
  unfold planBagTable onInterval
  rintro ⟨hl,hhi⟩
  by_cases h : j < i
  · have hmul := Nat.mul_le_mul_left p.capacity (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left p.capacity (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at hmul
    omega

private theorem planBagTable_end (p : ArrayPlan) {i : ℕ} (hi : i < p.bags) : planBagTable p i+p.capacity ≤ p.msg := by
  have h := Nat.mul_le_mul_left p.capacity (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at h
  unfold planBagTable ArrayPlan.msg
  omega

private theorem planBagTable_start (p : ArrayPlan) (i : ℕ) : p.active+p.bags ≤ planBagTable p i := by
  simp only [planBagTable, ArrayPlan.table]; omega

private def initOneZones (p : ArrayPlan) (i : ℕ) (x : ℕ) : Prop :=
  onInterval p.rank (p.vertices+p.vertices) x ∨ onInterval (planBagTable p i) p.capacity x

set_option maxHeartbeats 2200000 in
private theorem exec_initializeOneBag {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) (i : Fin D.count)
    (hA : ArraysAt (layoutPlan G L D) start) (hBag : localVal start .bag = i.val) :
    let p := layoutPlan G L D
    let a := m 19
    ∃ out t, t ≤ 1000*(inputCost (instanceWords G L D)+1)^2*p.capacity ∧
      HeapExec (programBound G L D) initializeBagTable start out t ∧
      (∀ r < a^(D.bag i).card, out (planBagTable p i.val+r) ≤ 1 ∧
        (out (planBagTable p i.val+r) = 1 ↔ initValue G L (D.bag i) a r)) ∧
      Frame start out (fun j => localsWritten (start 24) initOneLocal j ∨ initOneZones p i.val j) := by
  let p := layoutPlan G L D
  let a := m 19
  let N := (D.bag i).card
  let B := programBound G L D
  let W := fun j => localsWritten (start 24) initOneLocal j ∨ initOneZones p i.val j
  have hb := layoutPlan_stop G L D
  change p.stop ≤ B at hb
  have hStop := hb
  simp only [ArrayPlan.stop,ArrayPlan.mask,ArrayPlan.color,ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active] at hStop
  have hm : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hs24 : start 24 = m 24 := hf 24 (by omega)
  have hP24 : start 24 = p.heap := hA.heap
  have hs19 : start 19 = a := hf 19 (by omega)
  have hr : SpillRoom B start := ⟨by omega,by omega⟩
  have ha : 0 < a := (decoded_bounds h).1
  have hC := graphSize_le_input G L D
  have hLen := inputLength_le (instanceWords G L D)
  let I := inputCost (instanceWords G L D)+1
  have hN : N ≤ n := by simpa [N] using Finset.card_le_univ (D.bag i)
  have hNP : N ≤ p.vertices := hN
  have hiI : i.val ≤ I := by have := i.isLt; dsimp [I]; omega
  have haI : a ≤ I := (decoded_bounds h).2.2.1
  have hnI : n+1 ≤ I := by dsimp [I]; omega
  have hIB : I ≤ B := by
    have hmax := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    change 2^inputCost (instanceWords G L D) ≤ B at hmax
    exact (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hmax
  have haB : start 19 ≤ B := hs19.trans_le (haI.trans hIB)
  have hRb : start 24+64 ≤ p.rank := by simp only [ArrayPlan.rank,ArrayPlan.msg,ArrayPlan.table,ArrayPlan.active]; omega
  have hRC : p.color = p.rank+p.vertices := rfl
  have hVLen : (verticesOf (D.bag i)).length = N := by simp [verticesOf,N]
  obtain ⟨ptr,hH⟩ := decoded_bag_header h i hf hBag
  have hMax := hH.max_le
  rw [hVLen] at hMax
  have hCap : a^N ≤ p.capacity := by
    have hle := Nat.pow_le_pow_right ha hMax
    have hc : p.capacity = a^start 23 := by rw [← hs19]; exact hH.cap
    exact hle.trans_eq hc.symm
  have hCp : 0 < p.capacity := (pow_pos ha N).trans_le hCap
  obtain ⟨s,ts,hts,heS,hB,hFS⟩ := exec_prepareBag hr hA hH hb haB
  have hfS : Frame start s (scratchWrites (start 24) prepareWrites p.rank N) := by
    have hF : Frame start s (scratchWrites (start 24) prepareWrites p.rank (verticesOf (D.bag i)).length) := hFS
    rwa [hVLen] at hF
  have hsPrep : Frame start s (fun j => start 24 ≤ j) := hfS.scratchBelow (by omega)
  have hs : Frame m s (fun j => m 24 ≤ j) := hf.chainBelow hm hsPrep
  have hRegs (j : ℕ) (hj : j < 25) : s j = start j := hsPrep _ (by omega)
  have h24' := hRegs 24 (by decide)
  have hLs (v : Local) (hv : v ∉ prepareWrites) : localVal s v = localVal start v := hfS.scratchLocal hr.1 hRb hv
  have hsA := hA.transport hRegs (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hLs _ (by decide))
  have hsH := hH.transport hsPrep hA.heap hr.1 ((hLs .bag (by decide)).trans hBag)
  obtain ⟨out,t,ht,he,hTables,hF⟩ := exec_initPreparedRows h hs i ptr (planBagTable p i.val) hsA hsH hB
  have hF1 : Frame start s W := hfS.mono (by
    rintro j (⟨v, hv, e⟩ | ⟨hl,hh⟩)
    · exact Or.inl ⟨v,List.mem_append_left _ hv,e⟩
    · exact Or.inr (Or.inl ⟨hl,by omega⟩))
  have hF2 : Frame s out W := hF.mono (by
    intro j hj
    change initRowsWrites (s 24) p.rank p.color N (planBagTable p i.val) (a^N) j at hj
    rcases hj with ⟨v, hv, e⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩
    · exact Or.inl ⟨v,List.mem_append_right _ hv,e.trans (congrArg (·+v.ctorIdx) h24')⟩
    · exact Or.inr (Or.inl ⟨hl,by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨hl,by omega⟩))
  refine ⟨out,ts+t,?_,heS.seq he,hTables,hF1.trans hF2⟩
  change ts ≤ (verticesOf (D.bag i)).length*(29*start 19+100)+30*i.val+130 at hts
  rw [hVLen,hs19] at hts
  change t ≤ a^N*(400*(n+1)^2+21)+15 at ht
  change ts+t ≤ 1000*I^2*p.capacity
  have hT1 : N*(29*a+100) ≤ I*(29*I+100) := Nat.mul_le_mul (by omega) (by omega)
  have hT2 : a^N*(400*(n+1)^2+21) ≤ p.capacity*(400*I^2+21) := by
    exact Nat.mul_le_mul hCap (by have := Nat.pow_le_pow_left hnI 2; omega)
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hIp : I ≤ I^2 := by nlinarith
  have hI2 : 1 ≤ I^2 := by nlinarith
  have hS1 : ts+15 ≤ 350*I^2 := by nlinarith only [hT1,hts,hiI,hIp,hI1,hI2]
  have hS2 : 350*I^2 ≤ (350*I^2)*p.capacity := Nat.le_mul_of_pos_right _ hCp
  have hS3 : p.capacity*(400*I^2+21) + (350*I^2)*p.capacity ≤ 1000*I^2*p.capacity := by
    have mc : 400*I^2+21+350*I^2 ≤ 1000*I^2 := by omega
    calc
      _ = (400*I^2+21+350*I^2)*p.capacity := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ mc
  omega
private structure LeafSearchInput (m : ℕ → ℕ) (B size active tree : ℕ) (A : ℕ → ℕ) (E : ℕ → ℕ → ℕ) : Prop where
  room : SpillRoom B m
  activeReg : localVal m .activeBase = active
  sizeReg : m 20 = size
  treeReg : m 21 = tree
  activeLo : m 24+64 ≤ active
  activeHi : active+size ≤ B
  treeLo : 64 ≤ tree
  treeHi : tree+size*size ≤ m 24
  activeData : ∀ j < size, m (active+j) = A j ∧ A j ≤ 1
  adjData : ∀ i < size, ∀ j < size, m (tree+size*i+j) = E i j ∧ E i j ≤ 1

private def uniqueAdjacent (size : ℕ) (A : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (i j : ℕ) : Prop :=
  i < size ∧ j < size ∧ A i = 1 ∧ A j = 1 ∧ E i j = 1 ∧
    ∀ l < size, A l = 1 → E i l = 1 → l = j

private theorem uniqueAdjacent_iff_card {size : ℕ} {A : ℕ → ℕ} {E : ℕ → ℕ → ℕ} {i : ℕ}
    (hi : i < size) (hA : A i = 1) :
    (∃ j, uniqueAdjacent size A E i j) ↔ (scannedNeighbors (fun j => A j = 1 ∧ E i j = 1) size).card = 1 := by
  constructor
  · rintro ⟨j, _, hj, _, hjA, hjE, hu⟩
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext l
    simp only [scannedNeighbors,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    exact ⟨fun ⟨hl,hA,hE⟩ => hu l hl hA hE, fun he => he.symm ▸ ⟨hj,hjA,hjE⟩⟩
  · intro h
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    have hmem : j ∈ scannedNeighbors (fun j => A j = 1 ∧ E i j = 1) size := hj.symm ▸ Finset.mem_singleton_self _
    have hh : j<size ∧ A j=1 ∧ E i j=1 := by simpa [scannedNeighbors] using hmem
    refine ⟨j,hi,hh.1,hA,hh.2.1,hh.2.2,fun l hl ha he => ?_⟩
    have hm : l ∈ scannedNeighbors (fun j => A j = 1 ∧ E i j = 1) size := by simp [scannedNeighbors,hl,ha,he]
    simpa only [hj,Finset.mem_singleton] using hm

private def searchWrites : List Local := [.testLeaf,.leaf,.parent,.shift,.productFuel] ++ neighborScanWrites

private def scanCandidateActive : HeapStmt := heapSequence [setLocal .matched (.lit 0),
  setLocal .neighborCount (.lit 0), evalProduct .shift (.reg 20) (getLocal .testLeaf),
  setLocal .shift (.reg 21 .+. getLocal .shift), scanNeighbors,
  .branch ((getLocal .neighborCount .-. .lit 1) .+. (.lit 1 .-. getLocal .neighborCount)) .nop
    (.seq (setLocal .leaf (getLocal .testLeaf)) (setLocal .parent (getLocal .matched)))]

set_option maxHeartbeats 2600000 in
private theorem exec_findRemovableLeaf {B size active tree : ℕ} {m : ℕ → ℕ} {A : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (h : LeafSearchInput m B size active tree A E) :
    ∃ out t, t ≤ size*(100*size+200)+30 ∧ HeapExec B findRemovableLeaf m out t ∧
      (uniqueAdjacent size A E (localVal out .leaf) (localVal out .parent) ∨
        localVal out .leaf = size ∧ ¬ ∃ i j, uniqueAdjacent size A E i j) ∧
      Frame m out (localsWritten (m 24) searchWrites) := by
  let W := localsWritten (m 24) searchWrites
  let Found (j : ℕ) (s : ℕ → ℕ) := uniqueAdjacent size A E (localVal s .leaf) (localVal s .parent) ∨
    localVal s .leaf = size ∧ (∀ i < j, ¬∃ l, uniqueAdjacent size A E i l)
  let Inv (j : ℕ) (s : ℕ → ℕ) : Prop := Frame m s W ∧ Found j s
  have hS := h.room.1
  have hSL := h.room.2
  have hAL := h.activeLo
  have hAH := h.activeHi
  have hTL := h.treeLo
  have hTH := h.treeHi
  have hsize : size ≤ B := by omega
  have hOne : 1 ≤ B := by omega
  have room {s} (hf : Frame m s W) : SpillRoom B s := hf.spillRoom h.room
  have below {s} (hf : Frame m s W) (i : ℕ) (hi : i < m 24) : s i = m i := hf.belowLocal _ (by omega)
  have hadd {s} (hf : Frame m s W) (v : Local) (x : ℕ) (hv : v ∈ searchWrites) : Frame m (updateLocal s v x) W :=
    hf.addLocal hS hv x
  have keepInv {j s} (h : Inv j s) (x : ℕ) : Inv j (updateLocal s .testLeaf x) := by
    refine ⟨hadd h.1 .testLeaf x (by decide), ?_⟩
    unfold Found
    rw [localVal_update_ne (room h.1).1 (by decide : Local.leaf ≠ Local.testLeaf),
      localVal_update_ne (room h.1).1 (by decide : Local.parent ≠ Local.testLeaf)]
    exact h.2
  have extend (j : ℕ) {s out} (h : Found j s) (hf : ¬∃ l, uniqueAdjacent size A E j l)
      (hL : localVal out .leaf = localVal s .leaf) (hP : localVal out .parent = localVal s .parent) : Found (j+1) out := by
    unfold Found
    rw [hL,hP]
    rcases h with h | ⟨hl, hn⟩
    · exact Or.inl h
    · refine Or.inr ⟨hl, fun i hi => ?_⟩
      by_cases e : i=j
      · simpa only [e] using hf
      · exact hn i (by omega)
  let body := HeapStmt.branch (atIndex (getLocal .activeBase) (getLocal .testLeaf)) scanCandidateActive .nop
  have step : ∀ j < size, ∀ s, Inv j s → localVal s .testLeaf = j →
      ∃ out t, t ≤ 100*size+165 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .testLeaf = j := by
    intro j hj s hs hJ
    have hActive := h.activeData j hj
    have hAdata : s (active+j) = A j :=
      (hs.1 _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)).trans hActive.1
    have hG := localIndex_bounds (r := .activeBase) (v := .testLeaf) (room hs.1)
      ((hs.1.keepsLocal hS (by decide)).trans h.activeReg) hJ (by omega) (by omega) hAdata (hActive.2.trans hOne)
    have hTest : TestAllowed B s (atIndex (getLocal .activeBase) (getLocal .testLeaf)) := ⟨hG.1,by decide⟩
    by_cases hThis : A j = 1
    · have hmul : size*j+size ≤ size*size := by
        calc
          size*j+size = size*(j+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hj
      let u := updateLocal s .matched 0
      let v := updateLocal u .neighborCount 0
      have heU := exec_setLocal_bit (dest := .matched) (room hs.1) (Nat.zero_le B)
      have hu : Frame m u W := hadd hs.1 .matched 0 (by decide)
      have heV := exec_setLocal_bit (dest := .neighborCount) (room hu) (Nat.zero_le B)
      have hv : Frame m v W := hadd hu .neighborCount 0 (by decide)
      have hvJ : localVal v .testLeaf = j := (localVal_update_ne (room hu).1 (by decide)).trans
        ((localVal_update_ne (room hs.1).1 (by decide)).trans hJ)
      have hv20 : v 20 = size := (below hv _ (by omega)).trans h.sizeReg
      let w := writeProduct v .shift (size*j) 0
      obtain ⟨tw,htw,heW'⟩ := exec_evalProduct .shift (.reg 20) (getLocal .testLeaf) (room hv) (by decide)
        (getLocal_bounds (room hv) (hvJ.trans_le (by omega))) (by decide) (by decide)
        (fun x fuel => by
          have hf := hadd (hadd hv .productFuel fuel (by decide)) .shift x (by decide)
          have hval := (below hf 20 (by omega)).trans h.sizeReg
          exact ⟨⟨by decide,hval.trans_le hsize⟩,hval.trans hv20.symm⟩)
        (by change v 20*localVal v .testLeaf ≤ B; rw [hv20,hvJ]; omega)
      have heW : HeapExec B (evalProduct .shift (.reg 20) (getLocal .testLeaf)) v w tw := by
        change HeapExec B _ v (writeProduct v .shift (v 20*localVal v .testLeaf) 0) tw at heW'
        simpa only [hv20,hvJ] using heW'
      change tw ≤ 8+5+localVal v .testLeaf*(1+25)+8 at htw
      rw [hvJ] at htw
      have hw : Frame m w W := hadd (hadd hv .productFuel 0 (by decide)) .shift (size*j) (by decide)
      have wShift : localVal w .shift = size*j := writeProduct_dest (room hv).1
      let z := updateLocal w .shift (tree+size*j)
      have heZ : HeapExec B (setLocal .shift (.reg 21 .+. getLocal .shift)) w z 10 := by
        have wTree : w 21 = tree := (below hw _ (by omega)).trans h.treeReg
        apply exec_setLocal_at (room hw)
        · refine ⟨⟨by decide,wTree.trans_le (by omega)⟩,getLocal_bounds (room hw) (wShift.trans_le (by omega)),?_⟩
          change w 21+localVal w .shift ≤ B; rw [wTree,wShift]; omega
        · decide
        · change w 21+localVal w .shift = _; rw [wTree,wShift]
      have hz : Frame m z W := hadd hw .shift (tree+size*j) (by decide)
      have hz24 : z 24 = m 24 := below hz 24 (by omega)
      have hwf := writeProduct_frame (room hv).1 Local.shift (size*j) 0
      have keepZ (v₀ : Local) (hw₀ : v₀ ≠ .shift) (hf₀ : v₀ ≠ .productFuel) : localVal z v₀ = localVal v v₀ :=
        (localVal_update_ne (room hw).1 hw₀).trans (hwf.keepsLocal (room hv).1 (by simp [hw₀,hf₀]))
      have initial : ScanNeighborInput z B size active (tree+size*j) A (E j) := by
        refine ⟨room hz,(below hz 20 (by omega)).trans h.sizeReg,
          ((hz.keepsLocal hS (by decide)).trans h.activeReg),localVal_update_self (room hw).1,
          by rwa [hz24],hAH,by omega,by rw [hz24]; omega,?_,?_,?_⟩
        · intro i hi
          exact ⟨(hz _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)).trans (h.activeData i hi).1,
            (h.activeData i hi).2⟩
        · intro i hi
          exact ⟨(below hz _ (by omega)).trans (h.adjData j hj i hi).1, (h.adjData j hj i hi).2⟩
        · exact (keepZ .neighborCount (by decide) (by decide)).trans (localVal_update_self (room hu).1)
      obtain ⟨x,tx,htx,heX,count,matchOne,fx⟩ := exec_scanNeighbors initial
      have hx : Frame m x W := hz.trans (fx.mono (by
        rintro i ⟨v,hv,he⟩; exact ⟨v,List.mem_append_right _ hv,he.trans (congrArg (·+v.ctorIdx) hz24)⟩))
      have xKeep (l : Local) (hL : l ∉ neighborScanWrites) (hW : l ≠ .shift) (hF : l ≠ .productFuel)
          (hN : l ≠ .neighborCount) (hM : l ≠ .matched) : localVal x l = localVal s l :=
        (fx.keepsLocal (room hz).1 hL).trans ((keepZ l hW hF).trans
          ((localVal_update_ne (room hu).1 hN).trans (localVal_update_ne (room hs.1).1 hM)))
      have xJ : localVal x .testLeaf = j := (xKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ
      let S := scannedNeighbors (fun i => A i=1 ∧ E j i=1) size
      have count' : localVal x .neighborCount = S.card := count
      have hCount : localVal x .neighborCount ≤ B := count'.trans_le ((Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_range size) |>.trans hsize)
      let neq := (getLocal .neighborCount .-. .lit 1) .+. (.lit 1 .-. getLocal .neighborCount)
      have hvGuard : neq.eval x = (localVal x .neighborCount-1)+(1-localVal x .neighborCount) := rfl
      have hGuard : TestAllowed B x neq := by
        refine ⟨⟨⟨getLocal_bounds (room hx) hCount,hOne⟩,⟨hOne,getLocal_bounds (room hx) hCount⟩,?_⟩,by decide⟩
        change neq.eval x ≤ B; rw [hvGuard]; omega
      let finish := HeapStmt.seq (setLocal .leaf (getLocal .testLeaf)) (setLocal .parent (getLocal .matched))
      have wrap (out : ℕ → ℕ) (t : ℕ) (ht : t ≤ 30) (hf : Frame m out W) (hfnd : Found (j+1) out)
          (hh : localVal out .testLeaf = j) (he : HeapExec B (.branch neq .nop finish) x out t) :
          ∃ out t, t ≤ 100*size+165 ∧ HeapExec B body s out t ∧ Inv (j+1) out ∧ localVal out .testLeaf = j := by
        have he' : HeapExec B scanCandidateActive s out _ := heU.seq (heV.seq (heW.seq (heZ.seq (heX.seq (he.seq HeapExec.nop)))))
        have hb := HeapExec.branch_true (no := HeapStmt.nop) hTest (hG.2.trans_ne (by omega)) he'
        refine ⟨out,_,?_,hb,⟨hf,hfnd⟩,hh⟩
        change 10+1+(5+(5+(tw+(10+(tx+(t+0))))))+1 ≤ _
        omega
      by_cases hEq : S.card = 1
      · have hSNe : S.Nonempty := Finset.card_pos.mp (hEq.symm ▸ (by decide : 0 < 1))
        have hm : localVal x .matched ∈ S := matchOne hSNe
        have hmd : localVal x .matched < size ∧ A (localVal x .matched)=1 ∧ E j (localVal x .matched)=1 := by
          simpa [S,scannedNeighbors] using hm
        have hu : uniqueAdjacent size A E j (localVal x .matched) := by
          refine ⟨hj,hmd.1,hThis,hmd.2.1,hmd.2.2,fun l hl ha he => ?_⟩
          have hmem : l ∈ S := by simp [S,scannedNeighbors,hl,ha,he]
          exact Finset.card_le_one.mp (show S.card ≤ 1 from hEq.le) l hmem _ hm
        let pre := updateLocal x .leaf j
        let out := updateLocal pre .parent (localVal x .matched)
        have hPre := hadd hx .leaf j (by decide)
        have hePre : HeapExec B (setLocal .leaf (getLocal .testLeaf)) x pre 8 :=
          exec_setLocal_fromLocal (room hx) xJ (by omega)
        have heOut : HeapExec B (setLocal .parent (getLocal .matched)) pre out 8 :=
          exec_setLocal_fromLocal (room hPre) (localVal_update_ne (room hx).1 (by decide)) (by omega)
        have hL : localVal out .leaf = j := (localVal_update_ne (room hPre).1 (by decide)).trans (localVal_update_self (room hx).1)
        have hP : localVal out .parent = localVal x .matched := localVal_update_self (room hPre).1
        have hFound : Found (j+1) out := Or.inl (by rwa [hL,hP])
        have hOut := hadd hPre .parent (localVal x .matched) (by decide)
        have test : neq.eval x = 0 := by rw [hvGuard,count',hEq]
        exact wrap out _ (by decide) hOut hFound
          ((localVal_update_ne (room hPre).1 (by decide)).trans ((localVal_update_ne (room hx).1 (by decide)).trans xJ))
          (.branch_false hGuard test (hePre.seq heOut))
      · have hFail : ¬∃ l, uniqueAdjacent size A E j l := (uniqueAdjacent_iff_card hj hThis).not.mpr hEq
        have test : neq.eval x ≠ 0 := by rw [hvGuard,count']; omega
        exact wrap x _ (by decide) hx (extend j hs.2 hFail (xKeep _ (by decide) (by decide) (by decide) (by decide) (by decide))
          (xKeep _ (by decide) (by decide) (by decide) (by decide) (by decide))) xJ (.branch_true hGuard test .nop)
    · have hZero : A j = 0 := by omega
      have hFail : ¬∃ l, uniqueAdjacent size A E j l := fun ⟨_,h⟩ => hThis h.2.2.1
      exact ⟨s,_,by change 11 ≤ _; omega,.branch_false hTest (hG.2.trans hZero) .nop,⟨hs.1,extend j hs.2 hFail rfl rfl⟩,hJ⟩
  let start := updateLocal m .leaf size
  have heStart := exec_setLocal_reg (dest := .leaf) h.room h.sizeReg (by decide) hsize
  have hStart : Inv 0 start := ⟨hadd (Frame.refl m W) .leaf size (by decide),Or.inr ⟨localVal_update_self hS, by omega⟩⟩
  have run := exec_loopRange .testLeaf (.reg 20) body Inv hsize (by decide)
    (fun _ _ hs => room hs.1) (fun _ _ hs => by
      have e := (below hs.1 20 (by omega)).trans h.sizeReg
      exact ⟨⟨by decide,e.trans_le hsize⟩,e⟩)
    (fun _ hs => keepInv hs 0) step (fun j _ _ hs _ => keepInv hs (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run start hStart
  change t ≤ size*(6+(100*size+165)+10+2)+6+5+1 at ht
  rw [show 6+(100*size+165)+10+2 = 100*size+183 by omega] at ht
  have hcap := Nat.mul_le_mul_left size (show 100*size+183 ≤ 100*size+200 by omega)
  refine ⟨out,_,?_,heStart.seq (he.seq HeapExec.nop),?_,ho.1⟩
  · change 5+(t+0) ≤ _; omega
  · rcases ho.2 with h | ⟨hl,hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨hl,fun ⟨i,j,h⟩ => hn i h.1 ⟨j,h⟩⟩
private def messageUpdate (mark : Bool) : HeapStmt :=
  if mark then setIndex (getLocal .messageBase) (getLocal .key) (.lit 1)
  else setIndex (getLocal .tablePtr) (getLocal .row) (atIndex (getLocal .messageBase) (getLocal .key))

private def messageRow (mark : Bool) : HeapStmt := heapSequence [
  .branch (atIndex (getLocal .tablePtr) (getLocal .row)) (.seq separatorKey (messageUpdate mark)) .nop,
  bumpRanks]

private def messageWrites : List Local := keyWrites ++ bumpWrites

private def messageRowZones (rank len : ℕ) (cell : Option ℕ) (j : ℕ) : Prop :=
  onInterval rank len j ∨ cell = some j

private structure MessageRowInput (m : ℕ → ℕ) (B a row bp rp mp table msg capacity : ℕ) (vertices : ℕ → ℕ)
    (ds : List ℕ) (terms : List (ℕ×Bool)) : Prop where
  key : KeyInput m B a bp rp mp vertices terms
  digitsLength : ds.length = terms.length
  digits : ∀ d ∈ ds, d < a
  read : readSlice m rp ds
  tableReg : localVal m .tablePtr = table
  rowReg : localVal m .row = row
  messageReg : localVal m .messageBase = msg
  msgBound : a^terms.length ≤ capacity
  rowLo : m 24+64 ≤ table+row
  rowHi : table+row < msg
  msgHi : msg+capacity ≤ rp
  bit : m (table+row) ≤ 1
  msgBits : ∀ j < capacity, m (msg+j) ≤ 1

private def messageCell {B a row bp rp mp table msg capacity : ℕ} {m : ℕ → ℕ} {vertices : ℕ → ℕ}
    {ds : List ℕ} {terms : List (ℕ×Bool)} (_ : MessageRowInput m B a row bp rp mp table msg capacity vertices ds terms)
    (mark : Bool) : Option ℕ := if m (table+row) = 0 then none else
      some (if mark then msg+maskedKey a terms else table+row)

set_option maxHeartbeats 2600000 in
private theorem exec_messageRow {B a row bp rp mp table msg capacity : ℕ} {m : ℕ → ℕ} {vertices : ℕ → ℕ}
    {ds : List ℕ} {terms : List (ℕ×Bool)} (h : MessageRowInput m B a row bp rp mp table msg capacity vertices ds terms)
    (mark : Bool) :
    ∃ out t, t ≤ terms.length*(29*a+180)+110 ∧ HeapExec B (messageRow mark) m out t ∧
      readSlice out rp (nextDigits a ds) ∧ localVal out .row = row ∧
      (∀ addr, messageCell h mark = some addr → out addr = if mark then 1 else m (msg+maskedKey a terms)) ∧
      Frame m out (fun j => localsWritten (m 24) messageWrites j ∨ messageRowZones rp terms.length (messageCell h mark) j) := by
  let W := fun j => localsWritten (m 24) messageWrites j ∨ messageRowZones rp terms.length (messageCell h mark) j
  let cell := messageCell h mark
  let key := maskedKey a terms
  let addr := if mark then msg+key else table+row
  let value := if mark then 1 else m (msg+key)
  have hr := h.key.room
  have hLow := hr.1
  have hHigh := hr.2
  have hrLo := h.key.ranksLo
  have hrHi := h.key.ranksHi
  have hRowLo := h.rowLo
  have hRowHi := h.rowHi
  have hMsgHi := h.msgHi
  have hBound : key < capacity := by
    have hk := maskedKey_lt h.key.radix_pos terms 0 h.key.digits
    rw [List.drop_zero] at hk
    exact hk.trans_le h.msgBound
  have hAddrLo : m 24+64 ≤ addr := by dsimp [addr]; split <;> omega
  have hAddrHi : addr < rp := by dsimp [addr]; split <;> omega
  have h1 : 1 ≤ B := by omega
  have hguard := localIndex_bounds (r := .tablePtr) (v := .row) hr h.tableReg h.rowReg
    (by omega) (by omega) rfl (h.bit.trans h1)
  have ready : TestAllowed B m (atIndex (getLocal .tablePtr) (getLocal .row)) := ⟨hguard.1,by decide⟩
  have below {s} (hf : Frame m s W) : Frame m s (fun j => m 24 ≤ j) := by
    apply hf.mono
    rintro j (⟨v, _, he⟩ | ⟨hl, _⟩ | he)
    · omega
    · omega
    · change cell = some j at he
      unfold cell messageCell at he
      split at he
      · simp at he
      · have h : addr = j := Option.some.inj he
        omega
  have msgStep : ∃ mid t, t ≤ terms.length*(29*a+110)+67 ∧
      HeapExec B (.branch (atIndex (getLocal .tablePtr) (getLocal .row)) (.seq separatorKey (messageUpdate mark)) .nop) m mid t ∧
      readSlice mid rp ds ∧ localVal mid .rankBase = rp ∧ localVal mid .vertexCount = ds.length ∧
      localVal mid .row = row ∧ Frame m mid W ∧ (∀ j, cell = some j → mid j = value) := by
    by_cases hZero : m (table+row) = 0
    · exact ⟨m,_, by
        change 10+1 ≤ _; omega,.branch_false ready (hguard.2.trans hZero) .nop,h.read,h.key.ranksReg,
        h.key.countReg.trans h.digitsLength.symm,h.rowReg,Frame.refl m W,
        fun j hj => by simp [cell,messageCell,hZero] at hj⟩
    · obtain ⟨s,ts,hts,heS,hsKey,hfS⟩ := exec_separatorKey h.key
      have hsK : localVal s .key = key := hsKey
      have hsRoom := hfS.spillRoom hr
      have hsMsg := (hfS.keepsLocal hLow (v := .messageBase) (by decide)).trans h.messageReg
      have hsTab := (hfS.keepsLocal hLow (v := .tablePtr) (by decide)).trans h.tableReg
      have hsRow := (hfS.keepsLocal hLow (v := .row) (by decide)).trans h.rowReg
      have hs24 : s 24 = m 24 := hfS.belowLocal _ (by omega)
      have hsData (j : ℕ) (hj : m 24+64 ≤ j) : s j = m j := by
        apply hfS; rintro ⟨v,_,e⟩; have := local_ctorIdx_lt v; omega
      let mid := Function.update s addr value
      have heM : ∃ tx, tx ≤ 20 ∧ HeapExec B (messageUpdate mark) s mid tx := by
        cases mark with
        | true =>
          have hh : HeapExec B (setIndex (getLocal .messageBase) (getLocal .key) (.lit 1)) s
              (Function.update s (msg+key) 1) 11 :=
            exec_setIndex_local hsRoom hsMsg hsK (by omega) (by omega) h1 (by decide) rfl
          exact ⟨11,by decide,hh⟩
        | false =>
          have hh := localIndex_bounds (r := .messageBase) (v := .key) hsRoom hsMsg hsK (by omega) (by omega)
            (hsData (msg+key) (by omega)) ((h.msgBits _ hBound).trans h1)
          have he : HeapExec B (setIndex (getLocal .tablePtr) (getLocal .row) (atIndex (getLocal .messageBase) (getLocal .key))) s
              (Function.update s (table+row) (m (msg+key))) 20 :=
            exec_setIndex_local hsRoom hsTab hsRow (by omega) (by omega) hh.1 (by decide) hh.2
          exact ⟨20,le_rfl,he⟩
      obtain ⟨tx,htx,heM⟩ := heM
      have hF : Frame m mid W := by
        have hfS' : Frame m s W := hfS.mono (by rintro j ⟨v,hv,he⟩; exact Or.inl ⟨v,List.mem_append_left _ hv,he⟩)
        apply hfS'.trans
        intro i hi
        apply Function.update_of_ne
        intro he
        apply hi
        right; right
        change messageCell h mark = some i
        rw [messageCell,if_neg hZero]
        exact congrArg some he.symm
      have keep (v : Local) : localVal mid v = localVal s v := by
        have mid24 : mid 24 = m 24 := below hF 24 (by omega)
        unfold localVal
        rw [mid24,hs24]
        exact Function.update_of_ne (by have := local_ctorIdx_lt v; omega) ..
      have he := HeapExec.branch_true (no := HeapStmt.nop) ready (hguard.2.trans_ne hZero) (heS.seq heM)
      refine ⟨mid,_,?_,he,?_, (keep .rankBase).trans ((hfS.keepsLocal hLow (by decide)).trans h.key.ranksReg),
        (keep .vertexCount).trans ((hfS.keepsLocal hLow (by decide)).trans (h.key.countReg.trans h.digitsLength.symm)),
        (keep .row).trans hsRow, hF, ?_⟩
      · change 10+1+(ts+tx)+1 ≤ _; omega
      · intro j hj
        change Function.update s addr value (rp+j) = _
        rw [Function.update_of_ne (by omega),hsData _ (by omega)]
        exact h.read j hj
      · intro i hi
        have heq : addr = i := by
          change messageCell h mark = some i at hi
          rw [messageCell,if_neg hZero] at hi
          exact Option.some.inj hi
        subst i
        exact Function.update_self ..
  obtain ⟨mid,u,hu,heM,hsRead,hsRank,hsN,hsRow,hsF,hsV⟩ := msgStep
  have hs24 : mid 24 = m 24 := below hsF _ (by omega)
  have hsA : mid 19 = a := (below hsF _ (by omega)).trans h.key.radix
  obtain ⟨out,t,ht,heT,hDigits,hoF⟩ := exec_bumpRanks ds mid ((below hsF).spillRoomBelow hr)
    (by rwa [hs24]) (by rw [h.digitsLength]; exact hrHi) h.key.radix_pos h.key.radix_bound hsA hsRank hsN hsRead h.digits
  have hF : Frame m out W := hsF.trans (hoF.mono (by
    rintro j (⟨v,hv,he⟩ | ⟨hl,hh⟩)
    · exact Or.inl ⟨v,List.mem_append_right _ hv,he.trans (congrArg (·+v.ctorIdx) hs24)⟩
    · exact Or.inr (Or.inl ⟨hl,by rwa [h.digitsLength] at hh⟩)))
  have hPres : localVal out .row = row := (hoF.scratchLocal ((below hsF).spillRoomBelow hr).1 (by rwa [hs24]) (by decide)).trans hsRow
  refine ⟨out,_,?_,heM.seq (heT.seq HeapExec.nop),hDigits,hPres,?_ ,hF⟩
  · rw [h.digitsLength] at ht
    change u+(t+0) ≤ _
    rw [Nat.mul_add] at hu ⊢
    omega
  · intro j hj
    have he : addr = j := by
      change messageCell h mark = some j at hj
      unfold messageCell at hj
      split at hj
      · simp at hj
      · exact Option.some.inj hj
    exact (hoF.memLocal (by omega) (by intro h; have := h.1; omega)).trans (hsV j hj)
private def passLocals : List Local := .row :: messageWrites

private def passZones (mark : Bool) (rp len msg capacity table rows j : ℕ) : Prop :=
  onInterval rp len j ∨ (if mark then onInterval msg capacity j else onInterval table rows j)

private def PassFrame (start out : ℕ → ℕ) (mark : Bool) (rp len msg capacity table rows : ℕ) : Prop :=
  Frame start out (fun j => localsWritten (start 24) passLocals j ∨ passZones mark rp len msg capacity table rows j)

private def MessageContent (m s : ℕ → ℕ) (mark : Bool) (step msg cap table rows : ℕ)
    (key : ℕ → ℕ) : Prop :=
  (∀ j < cap, s (msg+j) ≤ 1 ∧
    (s (msg+j) = 1 ↔ m (msg+j) = 1 ∨ (mark = true ∧ ∃ i < step, m (table+i) = 1 ∧ key i = j))) ∧
  (∀ j < rows, s (table+j) ≤ 1 ∧
    (s (table+j) = 1 ↔ m (table+j) = 1 ∧ (mark = false ∧ j < step → m (msg+key j) = 1)))

private theorem MessageContent.initial (m : ℕ → ℕ) (mark : Bool) (msg cap table rows : ℕ) (key : ℕ → ℕ)
    (hm : ∀ j < cap, m (msg+j) ≤ 1) (ht : ∀ j < rows, m (table+j) ≤ 1) :
    MessageContent m m mark 0 msg cap table rows key := by
  exact ⟨fun j hj => ⟨hm j hj,by simp⟩,fun j hj => ⟨ht j hj,by simp⟩⟩

set_option maxHeartbeats 2000000 in
private theorem MessageContent.step {m s out : ℕ → ℕ} {mark : Bool} {i msg cap table rows : ℕ}
    {key : ℕ → ℕ} (h : MessageContent m s mark i msg cap table rows key) (hi : i < rows)
    (hk : key i < cap) (hd : table+rows ≤ msg) (oldMsg : mark = false → ∀ j < cap, s (msg+j) = m (msg+j))
    (hkeep : ∀ x, (m (table+i) = 1 ∧ x = (if mark then msg+key i else table+i)) →
      out x = if mark then 1 else s (msg+key i))
    (hNoWrite : ∀ x, (onInterval msg cap x ∨ onInterval table rows x) → ¬ (m (table+i) = 1 ∧ x = (if mark then msg+key i else table+i)) → out x = s x) :
    MessageContent m out mark (i+1) msg cap table rows key := by
  cases mark with
  | true =>
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases he : m (table+i) = 1 ∧ key i = j
      · have hval : out (msg+j) = 1 := hkeep _ ⟨he.1,by simp [he.2]⟩
        rw [hval]
        exact ⟨le_rfl,fun _ => Or.inr ⟨rfl,i,by omega,he⟩,fun _ => rfl⟩
      · have hval := hNoWrite (msg+j) (Or.inl ⟨by omega,by omega⟩) (by
          simp only [if_true]; rintro ⟨h1,h2⟩; exact he ⟨h1,(Nat.add_left_cancel h2).symm⟩)
        refine ⟨hval.trans_le (h.1 j hj).1, ?_⟩
        rw [hval,(h.1 j hj).2]
        constructor
        · rintro (h | ⟨_,l,hl,hb,hk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rfl,l,by omega,hb,hk⟩
        · rintro (h | ⟨_,l,hl,hb,heq⟩)
          · exact Or.inl h
          · have hne : l ≠ i := fun ee => he ⟨ee ▸ hb,(congrArg key ee).symm.trans heq⟩
            exact Or.inr ⟨rfl,l,by omega,hb,heq⟩
    · intro j hj
      have hval := hNoWrite (table+j) (Or.inr ⟨by omega,by omega⟩) (by simp; omega)
      rw [hval]
      exact ⟨(h.2 j hj).1,by simpa using (h.2 j hj).2⟩
  | false =>
    refine ⟨?_,?_⟩
    · intro j hj
      have hval := hNoWrite (msg+j) (Or.inl ⟨by omega,by omega⟩) (by simp; omega)
      rw [hval]
      exact ⟨(h.1 j hj).1,by simpa using (h.1 j hj).2⟩
    · intro j hj
      by_cases he : j=i
      · subst j
        by_cases hbit : m (table+i) = 1
        · have hval : out (table+i) = m (msg+key i) := (hkeep _ ⟨hbit,rfl⟩).trans (oldMsg rfl _ hk)
          rw [hval]
          exact ⟨by rw [← oldMsg rfl _ hk]; exact (h.1 _ hk).1,by simp [hbit]⟩
        · have hval := hNoWrite (table+i) (Or.inr ⟨by omega,by omega⟩) (fun h => hbit h.1)
          refine ⟨hval.trans_le (h.2 i hi).1,?_⟩
          rw [hval,(h.2 i hi).2]
          simp [hbit]
      · have hval := hNoWrite (table+j) (Or.inr ⟨by omega,by omega⟩) (by simp; omega)
        rw [hval]
        have hlt : j < i+1 ↔ j < i := by omega
        simpa only [hlt] using h.2 j hj

private structure MessagePassInput (start : ℕ → ℕ) (B a len bp rp mp msg cap table : ℕ)
    (vertices : ℕ → ℕ) (terms : ℕ → List (ℕ×Bool)) (mark : Bool) : Prop where
  room : SpillRoom B start
  radix : start 19 = a
  aPos : 0 < a
  aBound : a ≤ B
  exponent : a^len ≤ cap
  rows : localVal start .stateCount = a^len
  ranks : localVal start .rankBase = rp
  tableReg : localVal start .tablePtr = table
  msgReg : localVal start .messageBase = msg
  ranksLo : start 24+64 ≤ rp
  ranksHi : rp+len ≤ B
  tableLo : start 24+64 ≤ table
  tableHi : table+a^len ≤ msg
  msgHi : msg+cap ≤ rp
  ranksZero : ∀ j < len, start (rp+j) = 0
  originalMsg : ∀ j < cap, start (msg+j) ≤ 1
  originalTable : ∀ j < a^len, start (table+j) ≤ 1
  termsLength : ∀ r, (terms r).length = len
  keyAt : ∀ r < a^len, ∀ s,
    PassFrame start s mark rp len msg cap table (a^len) → readSlice s rp (enumeratedDigits a len r) →
    KeyInput s B a bp rp mp vertices (terms r)

private theorem PassFrame.below {start out : ℕ → ℕ} {mark : Bool} {rp len msg cap table rows : ℕ}
    (f : PassFrame start out mark rp len msg cap table rows) (hr : start 24 ≤ rp)
    (ht : start 24 ≤ table) (hm : table ≤ msg) : Frame start out (fun i => start 24 ≤ i) := by
  apply f.mono
  rintro i (⟨v,_,he⟩ | ⟨hl,_⟩ | hi)
  · omega
  · omega
  · split at hi <;> have := hi.1 <;> omega

private theorem PassFrame.local {start out : ℕ → ℕ} {mark : Bool} {rp len msg cap table rows : ℕ}
    (f : PassFrame start out mark rp len msg cap table rows) (hr : start 24+64 ≤ rp)
    (ht : start 24+64 ≤ table) (hm : table ≤ msg) (h24 : out 24 = start 24) {v : Local} (hv : v ∉ passLocals) :
    localVal out v = localVal start v := by
  apply Frame.byLocalZones f h24 hv
  have := local_ctorIdx_lt v
  rintro (⟨he,_⟩ | hi)
  · omega
  · split at hi <;> have := hi.1 <;> omega

set_option maxHeartbeats 3000000 in
private theorem exec_messagePass {start : ℕ → ℕ} {B a n bp rp mp msg cap table : ℕ}
    {vertices : ℕ → ℕ} {terms : ℕ → List (ℕ×Bool)} {mark : Bool}
    (h : MessagePassInput start B a n bp rp mp msg cap table vertices terms mark) :
    ∃ out t, t ≤ (a^n)*(n*(29*a+180)+131)+15 ∧
      HeapExec B (loopRange .row (getLocal .stateCount) (messageRow mark)) start out t ∧
      MessageContent start out mark (a^n) msg cap table (a^n) (fun r => maskedKey a (terms r)) ∧
      PassFrame start out mark rp n msg cap table (a^n) := by
  let N := a^n
  let key := fun r => maskedKey a (terms r)
  let W := fun j => localsWritten (start 24) passLocals j ∨ passZones mark rp n msg cap table N j
  let Inv (i : ℕ) (s : ℕ → ℕ) := PassFrame start s mark rp n msg cap table N ∧
    readSlice s rp (enumeratedDigits a n i) ∧ MessageContent start s mark i msg cap table N key
  have hTLo := h.tableLo
  have hTHi := h.tableHi
  have hRLo := h.ranksLo
  have hRHi := h.ranksHi
  have hMH := h.msgHi
  have hMin := h.room.1
  have hMax := h.room.2
  have hNb : N ≤ B := by change table+N ≤ msg at hTHi; omega
  have below {s} (hf : PassFrame start s mark rp n msg cap table N) := hf.below (by omega) (by omega) (by omega)
  have s24 {s} (hf : PassFrame start s mark rp n msg cap table N) : s 24 = start 24 := below hf _ (by omega)
  have room {s} (hf : PassFrame start s mark rp n msg cap table N) := (below hf).spillRoomBelow h.room
  have keep {s} (hf : PassFrame start s mark rp n msg cap table N) (v : Local) (hv : v ∉ passLocals) :
      localVal s v = localVal start v := hf.local hRLo hTLo (by omega) (s24 hf) hv
  have initSafe {s} {i} (hi : Inv i s) (x : ℕ) : Inv i (updateLocal s .row x) := by
    have hF := updateLocal_frame s .row x
    have hz : s 24 = start 24 := s24 hi.1
    have hh : Frame s (updateLocal s .row x) (localsWritten (start 24) [.row]) := by rwa [← hz]
    have hw : Frame s (updateLocal s .row x) W := hh.mono (by
      rintro j ⟨v,hv,he⟩
      simp only [List.mem_singleton] at hv; subst v
      exact Or.inl ⟨.row, by decide, he⟩)
    have eqAt (j : ℕ) (hj : start 24+64 ≤ j) : updateLocal s .row x j = s j :=
      hh _ (by rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)
    refine ⟨hi.1.trans hw,fun j hj => (eqAt (rp+j) (by omega)).trans (hi.2.1 j hj), ?_⟩
    exact ⟨fun j hj => by rw [eqAt _ (by omega)]; exact hi.2.2.1 j hj,
      fun j hj => by rw [eqAt _ (by omega)]; exact hi.2.2.2 j hj⟩
  have step : ∀ i < N, ∀ s, Inv i s → localVal s .row = i →
      ∃ out t, t ≤ n*(29*a+180)+110 ∧ HeapExec B (messageRow mark) s out t ∧ Inv (i+1) out ∧ localVal out .row = i := by
    intro i hi s hs hI
    let ds := enumeratedDigits a n i
    have hDS : ds.length = n ∧ (∀ d ∈ ds, d < a) ∧ Nat.ofDigits a ds = i % a^n := enumeratedDigits_spec h.aPos n i
    have hkI := h.keyAt i hi s hs.1 hs.2.1
    have hTerms := h.termsLength i
    have hKey : key i < cap := by
      have hk := maskedKey_lt hkI.radix_pos (terms i) 0 hkI.digits
      rw [List.drop_zero,hTerms] at hk
      exact hk.trans_le h.exponent
    have hOld (hh : mark = false) (j : ℕ) (hj : j < cap) : s (msg+j) = start (msg+j) := by
      apply hs.1
      rintro (⟨v, _, he⟩ | ⟨hl,_⟩ | hz)
      · have := local_ctorIdx_lt v; omega
      · omega
      · simp only [hh,Bool.false_eq_true,if_false] at hz
        have hh := hz.2
        change msg+j < table+(a^n) at hh
        omega
    have hp1 : s (table+i) = 1 ↔ start (table+i) = 1 := by
      have hh := (hs.2.2.2 i hi).2
      simp only [lt_irrefl, and_false, false_implies, and_true] at hh
      exact hh
    have hRowB := (hs.2.2.2 i hi).1
    have hInput : MessageRowInput s B a i bp rp mp table msg cap vertices ds (terms i) :=
      ⟨hkI,hDS.1.trans hTerms.symm,hDS.2.1,hs.2.1,
        (keep hs.1 .tablePtr (by decide)).trans h.tableReg,hI,(keep hs.1 .messageBase (by decide)).trans h.msgReg,
        by rw [hTerms]; exact h.exponent,by rw [s24 hs.1]; omega,by omega,hMH,hRowB, fun j hj => (hs.2.2.1 j hj).1⟩
    obtain ⟨out,t,ht,he,hoRanks,hoReg,hoData,hoFrame⟩ := exec_messageRow hInput mark
    have addrChoice (j : ℕ) : messageCell hInput mark = some j ↔
        start (table+i) = 1 ∧ j = (if mark then msg + key i else table+i) := by
      unfold messageCell key
      by_cases hz : s (table+i) = 0
      · rw [if_pos hz]
        have hneq : start (table+i) ≠ 1 := fun h1 => (by have := hp1.mpr h1; omega)
        simp [hneq]
      · rw [if_neg hz,Option.some.injEq]
        have h1 : s (table+i) = 1 := by omega
        simp [hp1.mp h1,eq_comm]
    have hFO : PassFrame start out mark rp n msg cap table N := hs.1.trans (hoFrame.mono (by
      rintro j (⟨v,hv,e⟩ | ⟨hl,hh⟩ | he)
      · exact Or.inl ⟨v,List.mem_cons_of_mem _ hv,e.trans (congrArg (·+v.ctorIdx) (s24 hs.1))⟩
      · exact Or.inr (Or.inl ⟨hl,by rwa [hTerms] at hh⟩)
      · have hj := (addrChoice j).mp he
        right; right
        by_cases hm : mark
        · have hmt : mark = true := hm
          rw [hmt] at hj ⊢
          simp only [if_true] at hj ⊢
          rw [hj.2]; exact ⟨by omega,by omega⟩
        · have hmf : mark = false := Bool.eq_false_of_not_eq_true hm
          rw [hmf] at hj ⊢
          simp only [Bool.false_eq_true,if_false] at hj ⊢
          rw [hj.2]; exact ⟨by omega,by omega⟩))
    have hContent : MessageContent start out mark (i+1) msg cap table N key := by
      apply MessageContent.step hs.2.2 hi hKey hTHi hOld
      · intro x hx
        exact hoData _ ((addrChoice _).mpr hx)
      · intro x hArea hx
        change ¬ (start (table+i) = 1 ∧ x = _) at hx
        -- Only table and message addresses are used by the content lemma. Prove its update formulas below separately.
        by_cases hp : onInterval rp (terms i).length x
        · have bad : ¬ (onInterval msg cap x ∨ onInterval table N x) := by
            rintro (⟨_,hh⟩ | ⟨_,hh⟩) <;> have hl := hp.1 <;> omega
          exact (bad hArea).elim
        apply hoFrame
        rintro (⟨v,_,e⟩ | hr | he)
        · rcases hArea with ⟨hLo,_⟩ | ⟨hLo,_⟩ <;> have := local_ctorIdx_lt v <;> have := s24 hs.1 <;> omega
        · exact hp hr
        · exact hx ((addrChoice _).mp he)
    refine ⟨out,t,by simpa only [hTerms] using ht,he,⟨hFO,?_,hContent⟩,hoReg⟩
    change readSlice out rp (enumeratedDigits a n (i+1))
    rw [show enumeratedDigits a n (i+1) = nextDigits a ds from Function.iterate_succ_apply' ..]
    exact hoRanks
  have hInit : Inv 0 start := by
    refine ⟨Frame.refl start W,?_,MessageContent.initial start mark msg cap table N key h.originalMsg h.originalTable⟩
    intro j hj
    change j < (List.replicate n 0).length at hj
    simpa [enumeratedDigits, List.getD_replicate] using h.ranksZero j (by simpa using hj)
  have run := exec_loopRange .row (getLocal .stateCount) (messageRow mark) Inv hNb (by decide)
    (fun _ _ hs => room hs.1) (fun _ _ hs => by
      have he := (keep hs.1 .stateCount (by decide)).trans h.rows
      exact ⟨getLocal_bounds (room hs.1) (he.trans_le hNb),he⟩)
    (fun _ hs => initSafe hs 0) step (fun i _ _ hs _ => initSafe hs (i+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run start hInit
  change t ≤ N*(9+(n*(29*a+180)+110)+10+2)+9+5+1 at ht
  rw [show 9+(n*(29*a+180)+110)+10+2 = n*(29*a+180)+131 by omega] at ht
  exact ⟨out,t,by omega,he,ho.2.2,ho.1⟩
private def sideWrites : List Local := .bag :: (prepareWrites ++ maskWrites)
private def sideZones (p : ArrayPlan) (j : ℕ) : Prop := onInterval p.rank p.vertices j ∨ onInterval p.mask p.vertices j
private def SideFrame (p : ArrayPlan) (start out : ℕ → ℕ) : Prop :=
  Frame start out (fun j => localsWritten (start 24) sideWrites j ∨ sideZones p j)

private theorem ArrayPlan.ranges (p : ArrayPlan) :
    p.heap+64 ≤ p.active ∧ p.active+p.bags ≤ p.table ∧ p.table ≤ p.msg ∧ p.msg+p.capacity ≤ p.rank ∧
    p.rank+p.vertices ≤ p.color ∧ p.color+p.vertices ≤ p.mask ∧ p.mask+p.vertices ≤ p.stop := by
  simp only [ArrayPlan.active,ArrayPlan.table,ArrayPlan.msg,ArrayPlan.rank,ArrayPlan.color,ArrayPlan.mask,ArrayPlan.stop]
  omega

private theorem SideFrame.below {p : ArrayPlan} {start out : ℕ → ℕ} (h : SideFrame p start out) (hp : start 24 = p.heap) :
    Frame start out (fun j => start 24 ≤ j) := by
  obtain ⟨_,_,_,hR,hC,hM,_⟩ := p.ranges
  have hp' : p.heap+64 ≤ p.msg := by have := p.ranges; omega
  exact h.mono (by rintro j (⟨v,_,he⟩ | ⟨he,_⟩ | ⟨he,_⟩) <;> omega)

private theorem SideFrame.keepsLocal {p : ArrayPlan} {start out : ℕ → ℕ} (h : SideFrame p start out)
    (hp : start 24 = p.heap) (hlo : 64 ≤ p.heap) {v : Local} (hv : v ∉ sideWrites) : localVal out v = localVal start v := by
  obtain ⟨hA,hT,hMsg,hR,hC,hM,_⟩ := p.ranges
  apply Frame.byLocalZones h (h.below hp 24 (by omega)) hv
  rintro (⟨he,_⟩ | ⟨he,_⟩) <;> have := local_ctorIdx_lt v <;> omega

private theorem SideFrame.read_before_rank {p : ArrayPlan} {start out : ℕ → ℕ} (h : SideFrame p start out)
    (hp : start 24 = p.heap) (i : ℕ) (hl : p.heap+64 ≤ i) (hi : i < p.rank) : out i = start i := by
  have hRange := p.ranges
  apply h
  rintro (⟨v,_,he⟩ | ⟨he,_⟩ | ⟨he,_⟩) <;> have := hRange.2.2.2.2.1 <;> have := hRange.2.2.2.2.2.1
  · have := local_ctorIdx_lt v; omega
  all_goals omega

private theorem mask_vertex_membership {n : ℕ} (Y : Finset (Fin n)) (v : Fin n) :
    (∃ j < Y.card, rowVertex Y j = v.val) ↔ v ∈ Y := by
  constructor
  · rintro ⟨j,hj,he⟩
    have hh : rowVertex Y j = (Y.orderIsoOfFin rfl ⟨j,hj⟩).val.val := valuesOf_get Y ⟨j,hj⟩
    have hv : (Y.orderIsoOfFin rfl ⟨j,hj⟩).val = v := Fin.ext (hh.symm.trans he)
    exact hv ▸ (Y.orderIsoOfFin rfl ⟨j,hj⟩).prop
  · intro hv
    let j := (Y.orderIsoOfFin rfl).symm ⟨v,hv⟩
    exact ⟨j.val,j.isLt,(valuesOf_get Y j).trans (congrArg (fun x : Y => x.val.val) (OrderIso.apply_symm_apply ..))⟩

private theorem maskInput_from_decoded {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m s : ℕ → ℕ} (h : DecodedLayout G L D m) (i : Fin D.count)
    (hf : Frame m s (fun j => m 24 ≤ j))
    (hA : ArraysAt (layoutPlan G L D) s) {v : Local} (hv : v ∉ maskWrites) (hsel : localVal s v = i.val) :
    ∃ ptr, MaskInput s (programBound G L D) n (layoutPlan G L D).mask i.val ptr (D.bag i).card v (rowVertex (D.bag i)) := by
  let p := layoutPlan G L D
  let B := programBound G L D
  change ∃ ptr, MaskInput s B n p.mask i.val ptr (D.bag i).card v (rowVertex (D.bag i))
  have hb := layoutPlan_stop G L D
  change p.stop ≤ B at hb
  have hrng := p.ranges
  obtain ⟨hA0,hT0,hM0,hR0,hC0,hMk0,hStop⟩ := hrng
  have hm : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hs : s 24 = m 24 := hf 24 (by omega)
  have hsp : s 24 = p.heap := hA.heap
  have hslo : 64 ≤ s 24 := by omega
  let tmp := updateLocal s .bag i.val
  have ftmp : Frame s tmp (fun i => s 24 ≤ i) := (updateLocal_frame s .bag i.val).belowLocal
  obtain ⟨ptr,hh⟩ := decoded_bag_header h i (hf.chainBelow hm ftmp) (localVal_update_self hslo)
  have hlo' : tmp 22 = s 22 := ftmp _ (by omega)
  have hi' : tmp 22+i.val < p.heap := hh.lookup_hi
  have hptr' : ptr+1+(verticesOf (D.bag i)).length ≤ p.heap := hh.ptr_hi
  have hlen : (verticesOf (D.bag i)).length = (D.bag i).card := by simp [verticesOf]
  refine ⟨ptr,⟨⟨hslo,by omega⟩,hA.nReg,hA.mask,hsel,hv,by omega,?_ ,?_ ,?_,?_,hh.ptr_lo,?_ ,?_,?_⟩⟩
  · exact hStop.trans hb
  · rw [← hlo']; exact hh.lookup_lo
  · rw [← hlo',hsp]; exact hh.lookup_hi
  · rw [← hlo',← ftmp _ (by omega)]; exact hh.lookup
  · rw [← hlen,hsp]; exact hh.ptr_hi
  · rw [← hlen,← ftmp _ (by omega)]; exact hh.count
  · intro j hj
    have hj' : j < (verticesOf (D.bag i)).length := by rwa [hlen]
    refine ⟨(ftmp _ (by omega)).symm.trans (hh.row j hj'), ?_⟩
    exact (valuesOf_get (D.bag i) ⟨j,hj⟩).trans_lt (Fin.isLt _)

private def sideSetup (own other : Local) : HeapStmt :=
  .seq (setLocal .bag (getLocal own)) (.seq prepareBag (bagMask (getLocal other)))

set_option maxHeartbeats 3200000 in
private theorem exec_sideSetup {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) (i j : Fin D.count) {own other : Local}
    (hOwn : localVal start own = i.val) (hOther : localVal start other = j.val)
    (hV : other ∉ sideWrites) (hA : ArraysAt (layoutPlan G L D) start) :
    let p := layoutPlan G L D
    ∃ out t ptr, t ≤ 500*(inputCost (instanceWords G L D)+1)^2 ∧
      HeapExec (programBound G L D) (sideSetup own other) start out t ∧
      ArraysAt p out ∧ BagHeader p out i.val (planBagTable p i.val) ptr (verticesOf (D.bag i)) ∧
      BagPrepared p out (planBagTable p i.val) ptr (verticesOf (D.bag i)) ∧
      (∀ v : Fin n, out (p.mask+v.val) = if v ∈ D.bag j then 1 else 0) ∧ SideFrame p start out := by
  let p := layoutPlan G L D
  let B := programBound G L D
  let I := inputCost (instanceWords G L D)+1
  have hb := layoutPlan_stop G L D
  change p.stop ≤ B at hb
  obtain ⟨hA0,hT0,hM0,hR0,hC0,hM1,hStop⟩ := p.ranges
  have hm : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hS24 : start 24 = m 24 := hf 24 (by omega)
  have hSPlan : start 24 = p.heap := hA.heap
  have hSlo : 64 ≤ start 24 := by omega
  have hr : SpillRoom B start := ⟨hSlo,by omega⟩
  have hNb : n = p.vertices := rfl
  have hDb : D.count = p.bags := rfl
  have hiLt := i.isLt
  have hnB : n ≤ B := by omega
  have hiB : i.val ≤ B := by omega
  have hRB : start 24+64 ≤ p.rank := by omega
  have hm19 : start 19 = m 19 := hf 19 (by omega)
  have hMaxA : m 19 ≤ I := (decoded_bounds h).2.2.1
  have hIB : I ≤ B := by
    have hmax := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    change 2^inputCost (instanceWords G L D) ≤ B at hmax
    exact (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hmax
  have hSize := graphSize_le_input G L D
  have hSz := inputLength_le (instanceWords G L D)
  have hnI : n ≤ I := by dsimp [I]; omega
  have hiI : i.val ≤ I := by dsimp [I]; omega
  let s := updateLocal start .bag i.val
  have heS : HeapExec B (setLocal .bag (getLocal own)) start s 8 := exec_setLocal_fromLocal hr hOwn hiB
  have hfS : SideFrame p start s := (updateLocal_frame start .bag i.val).mono (by
    rintro x ⟨v,hv,he⟩; simp only [List.mem_singleton] at hv; subst v; exact Or.inl ⟨.bag,by decide,he⟩)
  have hsA : ArraysAt p s := hA.transport (heS.preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hfS.keepsLocal hSPlan (by omega) (by decide))
  have hsRoom := hr.update .bag i.val
  have hsFrame := hf.chainBelow hm (hfS.below hSPlan)
  obtain ⟨ptr,hH⟩ := decoded_bag_header h i hsFrame (localVal_update_self hSlo)
  have hs19 : s 19 = m 19 := (heS.preservesRegisters 19 (by decide)).trans hm19
  obtain ⟨z,tz,htz,heZ,hP,hfZ⟩ := exec_prepareBag hsRoom hsA hH hb (hs19.trans_le (hMaxA.trans hIB))
  have hs24 : s 24 = start 24 := heS.preservesRegisters 24 (by decide)
  have hfZ' : Frame s z (scratchWrites (s 24) prepareWrites p.rank (verticesOf (D.bag i)).length) := hfZ
  have hz24 : z 24 = start 24 := (heZ.preservesRegisters 24 (by decide)).trans hs24
  have hAZ : SideFrame p start z := hfS.trans (hfZ.mono (by
    rintro q (⟨v,hv,he⟩ | ⟨hl,hh⟩)
    · exact Or.inl ⟨v,List.mem_cons_of_mem _ (List.mem_append_left _ hv),he.trans (congrArg (·+v.ctorIdx) hs24)⟩
    · have hL := hH.len_le
      change (verticesOf (D.bag i)).length ≤ p.vertices at hL
      exact Or.inr (Or.inl ⟨hl, by omega⟩)))
  have hzA : ArraysAt p z := hA.transport ((heS.seq heZ).preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hAZ.keepsLocal hSPlan (by omega) (by decide))
  have hzFrame := hf.chainBelow hm (hAZ.below hSPlan)
  have hVM : other ∉ maskWrites := fun hh => hV (List.mem_cons_of_mem _ (List.mem_append_right _ hh))
  have hoV := (hAZ.keepsLocal hSPlan (by omega) hV).trans hOther
  obtain ⟨_,hMask⟩ := maskInput_from_decoded h j hzFrame hzA hVM hoV
  obtain ⟨out,t,ht,he,hMaskOut,hF⟩ := exec_bagMask hMask
  have hout : SideFrame p start out := hAZ.trans (hF.mono (by
    rintro q (⟨v,hv,he⟩ | ⟨hl,hh⟩)
    · exact Or.inl ⟨v,List.mem_cons_of_mem _ (List.mem_append_right _ hv),he.trans (congrArg (·+v.ctorIdx) hz24)⟩
    · exact Or.inr (Or.inr ⟨hl, hh.trans_eq (congrArg (p.mask+·) hNb)⟩)))
  have hExec := heS.seq (heZ.seq he)
  have hOutA : ArraysAt p out := hA.transport (hExec.preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hout.keepsLocal hSPlan (by omega) (by decide))
  have hF' : Frame z out (scratchWrites (z 24) maskWrites p.mask n) := hF
  have hZRoom : SpillRoom B z := (hAZ.below hSPlan).spillRoomBelow hr
  have hMlo : z 24+64 ≤ p.mask := by omega
  have hZOut (v : Local) (hv : v ∉ maskWrites) : localVal out v = localVal z v := hF'.scratchLocal hZRoom.1 hMlo hv
  have hsLow : 64 ≤ s 24 := hsRoom.1
  have hOutBelow : Frame s out (fun j => s 24 ≤ j) := by
    have hzBelow := hfZ'.scratchBelow (by omega)
    apply hzBelow.chainBelow hsLow
    exact hF'.scratchBelow (by omega)
  have hOutBag : localVal out .bag = i.val := (hZOut .bag (by decide)).trans
    ((hfZ'.scratchLocal hsLow (by omega) (by decide)).trans hH.selected)
  have hOutH := hH.transport hOutBelow hsA.heap hsLow hOutBag
  have hPrep : BagPrepared p out (planBagTable p i.val) ptr (verticesOf (D.bag i)) := by
    refine ⟨(hZOut _ (by decide)).trans hP.bagPtr,(hZOut _ (by decide)).trans hP.count,?_,
      (hZOut _ (by decide)).trans hP.tablePtr, ?_⟩
    · rw [he.preservesRegisters 19 (by decide)]
      exact (hZOut _ (by decide)).trans hP.stateCount
    · intro l hl
      exact (hF'.memLocal (by omega) (by
        intro hh
        have hL : (verticesOf (D.bag i)).length ≤ p.vertices := hH.len_le
        have hlo : p.mask ≤ p.rank+l := hh.1
        omega)).trans (hP.ranks _ hl)
  refine ⟨out,_,ptr,?_,hExec,hOutA,hOutH,hPrep,?_,hout⟩
  · change 8+(tz+t) ≤ 500*I^2
    change tz ≤ (verticesOf (D.bag i)).length*(29*s 19+100)+30*i.val+130 at htz
    rw [hs19] at htz
    have hL : (verticesOf (D.bag i)).length ≤ n := by simpa [verticesOf] using Finset.card_le_univ (D.bag i)
    have hJ : (D.bag j).card ≤ n := by simpa using Finset.card_le_univ (D.bag j)
    have hz' := Nat.mul_le_mul (hL.trans hnI) (show 29*m 19+100 ≤ 29*I+100 by omega)
    have hI1 : 1 ≤ I := by dsimp [I]; omega
    have hIp : I ≤ I^2 := by nlinarith
    have hI2 : 1 ≤ I^2 := by nlinarith
    nlinarith only [htz,ht,hz',hiI,hJ,hnI,hIp,hI2]
  · intro v
    have hb := hMaskOut v.val v.isLt
    by_cases hv : v ∈ D.bag j
    · rw [if_pos hv]
      exact hb.2.mpr ((mask_vertex_membership (D.bag j) v).mpr hv)
    · rw [if_neg hv]
      have hnot := hb.2.not.mpr ((mask_vertex_membership (D.bag j) v).not.mpr hv)
      omega
private def sideTerms {n : ℕ} (X Y : Finset (Fin n)) (a r : ℕ) : List (ℕ×Bool) :=
  maskTerms X Y (enumeratedDigits a X.card r)

private def SidePassFrame (start out : ℕ → ℕ) (p : ArrayPlan) (mark : Bool) (i rows : ℕ) : Prop :=
  Frame start out (fun j => localsWritten (start 24) (sideWrites ++ passLocals) j ∨ sideZones p j ∨
    (if mark then onInterval p.msg p.capacity j else onInterval (planBagTable p i) rows j))

set_option maxRecDepth 4096 in
private theorem sideInput_from_prepared {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m) (hf : Frame m start (fun j => m 24 ≤ j))
    (i j : Fin D.count) (ptr : ℕ) (mark : Bool)
    (hA : ArraysAt (layoutPlan G L D) start)
    (hH : BagHeader (layoutPlan G L D) start i.val (planBagTable (layoutPlan G L D) i.val) ptr (verticesOf (D.bag i)))
    (hP : BagPrepared (layoutPlan G L D) start (planBagTable (layoutPlan G L D) i.val) ptr (verticesOf (D.bag i)))
    (hMask : ∀ v : Fin n, start ((layoutPlan G L D).mask+v.val) = if v ∈ D.bag j then 1 else 0)
    (hMsg : ∀ x < (layoutPlan G L D).capacity, start ((layoutPlan G L D).msg+x) ≤ 1)
    (hTab : ∀ x < (m 19)^(D.bag i).card, start (planBagTable (layoutPlan G L D) i.val+x) ≤ 1) :
    let p := layoutPlan G L D
    MessagePassInput start (programBound G L D) (m 19) (D.bag i).card (ptr+1) p.rank p.mask p.msg p.capacity
      (planBagTable p i.val) (rowVertex (D.bag i)) (sideTerms (D.bag i) (D.bag j) (m 19)) mark := by
  let p := layoutPlan G L D
  let X := D.bag i
  let Y := D.bag j
  let a := m 19
  let B := programBound G L D
  let N := X.card
  let table := planBagTable p i.val
  let terms := sideTerms X Y a
  change MessagePassInput start B a N (ptr+1) p.rank p.mask p.msg p.capacity table (rowVertex X) terms mark
  have hB := layoutPlan_stop G L D
  change p.stop ≤ B at hB
  obtain ⟨hR1,hR2,hR3,hR4,hR5,hR6,hR7⟩ := p.ranges
  have hMin : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hs24 : start 24 = m 24 := hf 24 (by omega)
  have hs19 : start 19 = a := hf 19 (by omega)
  have hPlan : start 24 = p.heap := hA.heap
  have hRoom : SpillRoom B start := ⟨by omega,by omega⟩
  have hApos : 0 < a := (decoded_bounds h).1
  have hAB : a ≤ B := by
    have hAinput := (decoded_bounds h).2.2.1
    have hball := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    exact hAinput.trans ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hball)
  have hLen : (verticesOf X).length = N := by simp [N,verticesOf]
  have hNn : N ≤ p.vertices := by simpa [p,layoutPlan,N] using Finset.card_le_univ X
  have hCaps : a^N ≤ p.capacity := by
    have hcap : p.capacity = a^start 23 := hs19 ▸ hH.cap
    rw [hcap]
    exact Nat.pow_le_pow_right hApos (hLen ▸ hH.max_le)
  have hTabLo : start 24+64 ≤ table := by have ht := planBagTable_start p i.val; omega
  have hTabHi : table+a^N ≤ p.msg := by have ht := planBagTable_end p i.isLt; omega
  have hrank : start 24+64 ≤ p.rank := by omega
  have hBHi : ptr+1+N ≤ start 24 := by rw [← hLen,hPlan]; exact hH.ptr_hi
  have hBLo : 64 ≤ ptr+1 := by have := hH.ptr_lo; omega
  have htLen (r) : (terms r).length = N := by simp [terms,sideTerms,maskTerms,N]
  have hState : localVal start .stateCount = a^N := by rw [hP.stateCount,hs19,hLen]
  refine ⟨hRoom,hs19,hApos,hAB,hCaps,hState,hA.rank,hP.tablePtr,hA.msg,hrank,by omega,hTabLo,hTabHi,hR4,
    ?_,hMsg,hTab,htLen,?_⟩
  · intro l hl; exact hP.ranks l (hLen.symm ▸ hl)
  · intro r hr s hs dr
    have hBelow := hs.below (by omega) (by omega) (by omega)
    have h24 : s 24 = start 24 := hBelow _ (by have := hRoom.1; omega)
    have keep (v : Local) (hv : v ∉ passLocals) := hs.local hrank hTabLo (by omega) h24 hv
    have hMaskLo : s 24+64 ≤ p.mask := by omega
    have hR := enumeratedDigits_spec hApos N r
    refine ⟨hBelow.spillRoomBelow hRoom,(hBelow 19 (by have := hRoom.1; omega)).trans hs19,hApos,hAB,
      by rw [htLen]; exact hCaps.trans (by omega),?_ ,(keep _ (by decide)).trans hP.bagPtr,(keep _ (by decide)).trans hA.rank,
      (keep _ (by decide)).trans hA.mask,hBLo,by rw [h24,htLen]; exact hBHi,by omega,by rw [htLen]; omega,hMaskLo,?_ ,?_⟩
    · rw [htLen]
      exact (keep _ (by decide)).trans (hP.count.trans hLen)
    · intro l
      have hl : l.val < N := by simpa only [htLen] using l.isLt
      let lf : Fin X.card := ⟨l.val,hl⟩
      let v := (X.orderIsoOfFin rfl lf).val
      have hv : rowVertex X l.val = v.val := valuesOf_get X lf
      have hvs : v.val < p.vertices := v.isLt
      have hMaskAddr : p.mask+v.val ≤ B := by omega
      have hRptr : s (ptr+1+l.val) = rowVertex X l.val :=
        (hBelow _ (by omega)).trans (hH.row _ (hLen.symm ▸ hl))
      have hRead : s (p.rank+l.val) = (enumeratedDigits a N r).getD l.val 0 := dr _ (hR.1.symm ▸ hl)
      have hTm := maskTerms_getD X Y (enumeratedDigits a N r) lf
      change (terms r).getD l.val (0,false) = ((enumeratedDigits a N r).getD l.val 0, decide (v ∈ Y)) at hTm
      rw [List.getD_eq_getElem _ _ l.isLt] at hTm
      have hmCell : s (p.mask+v.val) = start (p.mask+v.val) := by
        apply hs
        rintro (⟨q,_,he⟩ | ⟨_,hh⟩ | hh)
        · have := local_ctorIdx_lt q; omega
        · omega
        · split at hh <;> have := hh.2 <;> omega
      rw [hTm,hv]
      exact ⟨hRptr.trans hv,hRead,hMaskAddr, hmCell.trans (by simpa using hMask v)⟩
    · exact maskTerms_valid X Y hR.1 hR.2.1

set_option maxHeartbeats 2500000 in
private theorem exec_sidePass {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) (i j : Fin D.count) {own other : Local}
    (hOwn : localVal start own = i.val) (hOther : localVal start other = j.val)
    (hV : other ∉ sideWrites) (hA : ArraysAt (layoutPlan G L D) start) (mark : Bool)
    (hMsg : ∀ x < (layoutPlan G L D).capacity, start ((layoutPlan G L D).msg+x) ≤ 1)
    (hTab : ∀ x < (m 19)^(D.bag i).card, start (planBagTable (layoutPlan G L D) i.val+x) ≤ 1) :
    let p := layoutPlan G L D
    let a := m 19
    let I := inputCost (instanceWords G L D)+1
    ∃ out t, t ≤ 1000*I^2*p.capacity ∧
      HeapExec (programBound G L D) (.seq (sideSetup own other) (loopRange .row (getLocal .stateCount) (messageRow mark))) start out t ∧
      MessageContent start out mark (a^(D.bag i).card) p.msg p.capacity (planBagTable p i.val) (a^(D.bag i).card)
        (fun r => maskedKey a (sideTerms (D.bag i) (D.bag j) a r)) ∧
      SidePassFrame start out p mark i.val (a^(D.bag i).card) := by
  let p := layoutPlan G L D
  let a := m 19
  let N := (D.bag i).card
  let C := a^N
  let I := inputCost (instanceWords G L D)+1
  let table := planBagTable p i.val
  let key := fun r => maskedKey a (sideTerms (D.bag i) (D.bag j) a r)
  obtain ⟨s,ts,ptr,hts,heS,hAs,hHs,hPs,hMs,hFs⟩ := exec_sideSetup h hf i j hOwn hOther hV hA
  have hh : start 24 = p.heap := hA.heap
  have hMlo : 64 ≤ m 24 := (by omega : 64 ≤ 64+(instanceWords G L D).length).trans (decodedWords_end h)
  have hs24 : s 24 = start 24 := heS.preservesRegisters 24 (by decide)
  have hsFrame := hf.chainBelow hMlo (hFs.below hh)
  have hBelow := p.ranges
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hBelow
  have hCap : C ≤ p.capacity := by
    have ha := (decoded_bounds h).1
    have hs19 : s 19 = a := hsFrame _ (by omega)
    have hLen : (verticesOf (D.bag i)).length = N := by simp [verticesOf,N]
    have he : p.capacity = a^s 23 := hs19 ▸ hHs.cap
    rw [he]
    exact Nat.pow_le_pow_right ha (hLen ▸ hHs.max_le)
  have hPcap : 0 < p.capacity := (pow_pos (decoded_bounds h).1 N).trans_le hCap
  have hLo : p.heap+64 ≤ table := by have := planBagTable_start p i.val; omega
  have hHi : table+C ≤ p.msg := by have := planBagTable_end p i.isLt; omega
  have hfS : SideFrame p start s := hFs
  have hmEq (r : ℕ) (hr : r < p.capacity) : s (p.msg+r) = start (p.msg+r) := hfS.read_before_rank hh _ (by omega) (by omega)
  have htEq (r : ℕ) (hr : r < C) : s (table+r) = start (table+r) := hfS.read_before_rank hh _ (by omega) (by omega)
  have hIn := sideInput_from_prepared h hsFrame i j ptr mark hAs hHs hPs hMs
    (fun r hr => (hmEq r hr).trans_le (hMsg r hr)) (fun r hr => (htEq r hr).trans_le (hTab r hr))
  obtain ⟨out,t,ht,he,hC,hfOut⟩ := exec_messagePass hIn
  have hKey (r) : key r < p.capacity := by
    have hd := enumeratedDigits_spec (decoded_bounds h).1 N r
    have he := maskTerms_valid (D.bag i) (D.bag j) hd.1 hd.2.1
    have hk := maskedKey_lt (decoded_bounds h).1 (sideTerms (D.bag i) (D.bag j) a r) 0 he
    have hlen : (sideTerms (D.bag i) (D.bag j) a r).length = N := by simp [sideTerms,maskTerms,N]
    rw [List.drop_zero,hlen] at hk
    exact hk.trans_le hCap
  have hFinal : MessageContent start out mark C p.msg p.capacity table C key := by
    refine ⟨?_,?_⟩
    · intro e he
      have hc := hC.1 e he
      refine ⟨hc.1,?_⟩
      rw [hc.2,hmEq e he]
      constructor <;> rintro (h | ⟨hM,r,hr,hr',he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hM,r,hr,(htEq r hr).symm.trans hr',he⟩
      · exact Or.inl h
      · exact Or.inr ⟨hM,r,hr,(htEq r hr).trans hr',he⟩
    · intro e he
      have hc := hC.2 e he
      refine ⟨hc.1,?_⟩
      rw [hc.2,htEq e he,hmEq (key e) (hKey e)]
  have hfFinal : SidePassFrame start out p mark i.val C := by
    have hsF : Frame start s (fun j => localsWritten (start 24) (sideWrites ++ passLocals) j ∨ sideZones p j ∨
      (if mark then onInterval p.msg p.capacity j else onInterval table C j)) := hFs.mono (by
      rintro j (⟨v,hv,he⟩ | hb)
      · exact Or.inl ⟨v,List.mem_append_left _ hv,he⟩
      · exact Or.inr (Or.inl hb))
    apply hsF.trans
    intro j hj
    apply hfOut
    rintro (⟨v,hv,he⟩ | ⟨hl,hh'⟩ | hx)
    · exact hj (Or.inl ⟨v,List.mem_append_right _ hv,he.trans (congrArg (·+v.ctorIdx) hs24)⟩)
    · have hn : N ≤ p.vertices := by simpa [p,layoutPlan,N] using Finset.card_le_univ (D.bag i)
      have hl' : p.rank ≤ j := hl
      have hh'' : j < p.rank+N := hh'
      exact hj (Or.inr (Or.inl (Or.inl ⟨hl',by omega⟩)))
    · exact hj (Or.inr (Or.inr hx))
  refine ⟨out,ts+t,?_,heS.seq he,hFinal,hfFinal⟩
  change t ≤ C*(N*(29*a+180)+131)+15 at ht
  change ts ≤ 500*I^2 at hts
  change ts+t ≤ 1000*I^2*p.capacity
  have hIN : N ≤ I := by
    have hsize := graphSize_le_input G L D
    have hin := inputLength_le (instanceWords G L D)
    have hn : N ≤ n := by simpa [N] using Finset.card_le_univ (D.bag i)
    dsimp [I]; omega
  have hIA : a ≤ I := (decoded_bounds h).2.2.1
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hIP : I ≤ I^2 := by nlinarith
  have hI2 : 1 ≤ I^2 := by nlinarith
  have hCoef := Nat.mul_le_mul hIN (show 29*a+180 ≤ 29*I+180 by omega)
  have hc : N*(29*a+180)+131 ≤ 340*I^2 := by nlinarith only [hCoef,hIP,hI2]
  have hT := Nat.mul_le_mul hCap hc
  have hSS := Nat.le_mul_of_pos_right (515*I^2) hPcap
  calc
    _ ≤ 515*I^2 + p.capacity*(340*I^2) := by omega
    _ ≤ (515*I^2)*p.capacity + p.capacity*(340*I^2) := Nat.add_le_add_right hSS _
    _ = 855*I^2*p.capacity := by ring
    _ ≤ _ := by gcongr <;> decide
private def activeBit {b : ℕ} (S : Finset (Fin b)) (i : ℕ) : ℕ :=
  if hi : i < b then if ⟨i,hi⟩ ∈ S then 1 else 0 else 0

private def treeBit {b : ℕ} (T : GraphInput b) (i j : ℕ) : ℕ :=
  if hi : i < b then if hj : j < b then if T.graph.Adj ⟨i,hi⟩ ⟨j,hj⟩ then 1 else 0 else 0 else 0

private theorem decoded_tree_matrix {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m s : ℕ → ℕ} (h : DecodedLayout G L D m) (hf : Frame m s (fun j => m 24 ≤ j)) :
    readSlice s (treeStart G L+1) (graphMatrix D.tree) := by
  have hwords := h.words
  rw [instanceWords_chunks] at hwords
  have htree := readSlice_split (pre := (graphCode G ++ [k]) ++ rowCode (inputRows L))
      (body := graphCode D.tree) (post := rowCode (bagRows D)) hwords
  have hstart : 64 + ((graphCode G ++ [k]) ++ rowCode (inputRows L)).length = treeStart G L := by
    simp only [List.length_append,List.length_singleton,graphCode_length,treeStart,listStart]
    omega
  rw [hstart] at htree
  change readSlice m (treeStart G L) ([D.count] ++ graphMatrix D.tree) at htree
  have hm : readSlice m (treeStart G L+1) (graphMatrix D.tree) := readSlice_append_right htree
  apply readSlice_of_frame hm hf
  rw [graphMatrix_length]
  have hh := instanceWords_length G L D
  unfold bagStart at hh
  exact (show treeStart G L+1+D.count*D.count ≤ 64+(instanceWords G L D).length by omega).trans (decodedWords_end h)

private theorem real_leaf_iff {b : ℕ} (T : GraphInput b) (S : Finset (Fin b)) (l p : Fin b) :
    uniqueAdjacent b (activeBit S) (treeBit T) l.val p.val ↔ leafEdge T.graph S l p := by
  have hActive (i : Fin b) : activeBit S i.val = 1 ↔ i ∈ S := by
    simp only [activeBit,dif_pos i.isLt,Fin.eta]
    split <;> simp_all
  have hAdj (i j : Fin b) : treeBit T i.val j.val = 1 ↔ T.graph.Adj i j := by
    simp only [treeBit,dif_pos i.isLt,dif_pos j.isLt,Fin.eta]
    split <;> simp_all
  constructor
  · rintro ⟨_,_,hl,hp,he,hu⟩
    refine ⟨(hActive _).mp hl,(hActive _).mp hp,(hAdj ..).mp he,fun j hj hE => ?_⟩
    exact Fin.ext (hu j.val j.isLt ((hActive _).mpr hj) ((hAdj ..).mpr hE))
  · rintro ⟨hl,hp,he,hu⟩
    refine ⟨l.isLt,p.isLt,(hActive _).mpr hl,(hActive _).mpr hp,(hAdj ..).mpr he,fun j hj ha hE => ?_⟩
    let j' : Fin b := ⟨j,hj⟩
    exact congrArg Fin.val (hu j' ((hActive _).mp ha) ((hAdj ..).mp hE))

set_option maxHeartbeats 1900000 in
private theorem exec_decodedFindLeaf {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) {S : Finset (Fin D.count)}
    {P : ∀ i, Finset (BagState L (D.bag i))}
    (hD : DPStored (G := G) (D := D) (layoutPlan G L D) (m 19) start S P) (hS : 1 < S.card) :
    ∃ (out : ℕ → ℕ) (t : ℕ) (l p : Fin D.count), t ≤ D.count*(100*D.count+200)+30 ∧
      HeapExec (programBound G L D) findRemovableLeaf start out t ∧
      leafEdge D.tree.graph S l p ∧ localVal out .leaf = l.val ∧ localVal out .parent = p.val ∧
      Frame start out (localsWritten (start 24) searchWrites) := by
  let q := layoutPlan G L D
  let B := programBound G L D
  have hB := layoutPlan_stop G L D
  change q.stop ≤ B at hB
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := q.ranges
  have hM := decodedWords_end h
  have hMlo : 64 ≤ m 24 := by omega
  have h24 : start 24 = m 24 := hf 24 (by omega)
  have hHeap : start 24 = q.heap := hD.arrays.heap
  have hBound : q.bags = D.count := rfl
  have hTreeLo : 64 ≤ treeStart G L+1 := by simp [treeStart,listStart]; omega
  have hTreeHi : treeStart G L+1+D.count*D.count ≤ start 24 := by
    have hh := instanceWords_length G L D
    unfold bagStart at hh
    omega
  have hGraph := decoded_tree_matrix h hf
  have hIn : LeafSearchInput start B D.count q.active (treeStart G L+1) (activeBit S) (treeBit D.tree) := by
    refine ⟨⟨by omega,by omega⟩,hD.arrays.active,hD.arrays.bReg,(hf 21 (by omega)).trans h.treeGraphStart,
      by omega,by omega,hTreeLo,hTreeHi,?_,?_⟩
    · intro i hi
      exact ⟨by simpa only [activeBit,dif_pos hi] using hD.active ⟨i,hi⟩,
        by rw [activeBit,dif_pos hi]; split; exact le_rfl; exact Nat.zero_le _⟩
    · intro i hi j hj
      have hm := matrix_at D.tree hGraph ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨by simpa only [treeBit,dif_pos hi,dif_pos hj,Nat.mul_comm D.count i] using hm, ?_⟩
      rw [treeBit,dif_pos hi,dif_pos hj]; split; exact le_rfl; exact Nat.zero_le _
  obtain ⟨out,t,ht,he,hL,ho⟩ := exec_findRemovableLeaf hIn
  rcases hL with good | ⟨_,bad⟩
  · let l : Fin D.count := ⟨localVal out .leaf,good.1⟩
    let p : Fin D.count := ⟨localVal out .parent,good.2.1⟩
    exact ⟨out,t,l,p,ht,he,(real_leaf_iff _ S l p).mp good,rfl,rfl,ho⟩
  · obtain ⟨l,p,he⟩ := exists_leafEdge hD.tree hS
    exact (bad ⟨l.val,p.val,(real_leaf_iff _ S l p).mpr he⟩).elim
private theorem stateDigits_enumerated {n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Finset (Fin n)}
    (a : ℕ) (ha : 0 < a) (hL : ∀ v, (L v).card ≤ a) (f : BagState L X) :
    stateDigits f = enumeratedDigits a X.card (stateAddress a f) := by
  have hidx := stateAddress_lt ha (fun v _ => hL v) f
  have hspec := enumeratedDigits_spec ha X.card (stateAddress a f)
  refine bounded_digits_injective ha _ _ ?_ (stateDigits_lt f (fun v _ => hL v)) hspec.2.1 ?_
  · simpa [stateDigits] using hspec.1.symm
  · exact (hspec.2.2.trans (Nat.mod_eq_of_lt hidx)).symm

private theorem messageKey_of_row {n k a r : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    (ha : 0 < a) (hL : ∀ v, (L v).card ≤ a) (f : BagState L X) (hr : stateAddress a f = r) :
    maskedKey a (sideTerms X Y a r) = maskedKey a (maskTerms X Y (stateDigits f)) := by
  rw [← hr, sideTerms, ← stateDigits_enumerated a ha hL f]

private theorem messageKey_limit {n : ℕ} (X Y : Finset (Fin n)) {a : ℕ} (ha : 0 < a) (i : ℕ) :
    maskedKey a (sideTerms X Y a i) < a^X.card := by
  have hh := enumeratedDigits_spec ha X.card i
  have h := maskedKey_lt ha (sideTerms X Y a i) 0 (maskTerms_valid X Y hh.1 hh.2.1)
  simpa [sideTerms,maskTerms] using h

private theorem projectedMessage {n k a cap msg table : ℕ} {L : Fin n → Finset (Fin k)} {X Y : Finset (Fin n)}
    {m s : ℕ → ℕ} {T : Finset (BagState L X)} (ha : 0 < a) (hL : ∀ v, (L v).card ≤ a)
    (hMsg : ∀ q < cap, m (msg+q) = 0)
    (hTab : ∀ r < a^X.card, m (table+r) = 1 ↔ ∃ f ∈ T, stateAddress a f = r)
    (hRun : MessageContent m s true (a^X.card) msg cap table (a^X.card) (fun r => maskedKey a (sideTerms X Y a r)))
    (q : ℕ) (hq : q < cap) : s (msg+q) = 1 ↔ ∃ f ∈ T, maskedKey a (maskTerms X Y (stateDigits f)) = q := by
  rw [(hRun.1 q hq).2,hMsg q hq]
  constructor
  · rintro (h | ⟨_,r,hr,hB,hKey⟩)
    · omega
    · obtain ⟨f,hf,hAddr⟩ := (hTab r hr).mp hB
      exact ⟨f,hf,(messageKey_of_row ha hL f hAddr).symm.trans hKey⟩
  · rintro ⟨f,hf,hKey⟩
    let r := stateAddress a f
    have hr : r < a^X.card := stateAddress_lt ha (fun v _ => hL v) f
    exact Or.inr ⟨rfl,r,hr,(hTab r hr).mpr ⟨f,hf,rfl⟩,(messageKey_of_row ha hL f rfl).trans hKey⟩

private theorem updateMessageRow {b n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)}
    {l p : Fin b} {P : ∀ i, Finset (BagState L (X i))} {a r cap msg table : ℕ} {m s : ℕ → ℕ}
    (ha : 0 < a) (hL : ∀ v, (L v).card ≤ a) (hCap : a^(X p).card ≤ cap) (hr : r < a^(X p).card)
    (hMsg : ∀ q < cap, m (msg+q) = 1 ↔ ∃ f ∈ P l, maskedKey a (maskTerms (X l) (X p) (stateDigits f)) = q)
    (hTab : m (table+r) = 1 ↔ ∃ f ∈ P p, stateAddress a f = r)
    (hRun : MessageContent m s false (a^(X p).card) msg cap table (a^(X p).card) (fun r => maskedKey a (sideTerms (X p) (X l) a r))) :
    s (table+r) = 1 ↔ ∃ f ∈ eliminateTable l p P p, stateAddress a f = r := by
  have hk := (messageKey_limit (X p) (X l) ha r).trans_le hCap
  rw [(hRun.2 r hr).2,hTab,hMsg _ hk]
  simp only [true_and, hr, true_implies]
  constructor
  · rintro ⟨⟨f,hf,hfr⟩,g,hg,hKey⟩
    have he := messageKey_of_row (Y := X l) ha hL f hfr
    have hAgree := (separatorKey_match ha hL g f).mp (hKey.trans he)
    exact ⟨f,(mem_eliminateTable l p P p f).mpr ⟨hf,fun _ => ⟨g,hg,hAgree⟩⟩,hfr⟩
  · rintro ⟨f,hf,hfr⟩
    obtain ⟨hpf,hagree⟩ := (mem_eliminateTable l p P p f).mp hf
    obtain ⟨g,hg,hAgree⟩ := hagree rfl
    have he := messageKey_of_row (Y := X l) ha hL f hfr
    exact ⟨⟨f,hpf,hfr⟩,g,hg,((separatorKey_match ha hL g f).mpr hAgree).trans he.symm⟩

private theorem eliminateTable_of_ne {b n k : ℕ} {L : Fin n → Finset (Fin k)} {X : Fin b → Finset (Fin n)}
    {l p : Fin b} {P : ∀ i, Finset (BagState L (X i))} {i : Fin b} (hi : i ≠ p) :
    eliminateTable l p P i = P i := by
  ext f
  simp [mem_eliminateTable,updateParent,hi]
private def initAllWrites (p : ArrayPlan) (base : ℕ) (i : ℕ) : Prop :=
  localsWritten base (.bag :: initOneLocal) i ∨ p.table ≤ i

set_option maxHeartbeats 2300000 in
private theorem exec_initializeAllBags {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)} {D : TreeData n}
    {m start : ℕ → ℕ} (h : DecodedLayout G L D m) (hf : Frame m start (fun j => m 24 ≤ j))
    (hA : ArraysAt (layoutPlan G L D) start) :
    let p := layoutPlan G L D
    let a := m 19
    let I := inputCost (instanceWords G L D)+1
    ∃ out t, t ≤ D.count*(1000*I^2*p.capacity+18)+12 ∧
      HeapExec (programBound G L D) (loopRange .bag (.reg 20) initializeBagTable) start out t ∧
      (∀ i : Fin D.count, ∀ r < a^(D.bag i).card, out (planBagTable p i.val+r) ≤ 1 ∧
        (out (planBagTable p i.val+r) = 1 ↔ initValue G L (D.bag i) a r)) ∧
      Frame start out (initAllWrites p (start 24)) := by
  let p := layoutPlan G L D
  let a := m 19
  let I := inputCost (instanceWords G L D)+1
  let B := programBound G L D
  let W := initAllWrites p (start 24)
  have hB := layoutPlan_stop G L D
  change p.stop ≤ B at hB
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hms := decodedWords_end h
  have hMlo : 64 ≤ m 24 := by omega
  have hS24 : start 24 = m 24 := hf 24 (by omega)
  have hP24 : start 24 = p.heap := hA.heap
  have hL : 64 ≤ start 24 := by omega
  have hp : D.count = p.bags := rfl
  have hb : D.count ≤ B := by omega
  have hSpill : SpillRoom B start := ⟨hL,by omega⟩
  have hAPos : 0 < a := (decoded_bounds h).1
  have capacity (i : Fin D.count) : a^(D.bag i).card ≤ p.capacity := by
    have hc : p.capacity = a^(maxBag D.bag) := by rw [show a = rowMax 1 (inputRows L) from h.radix]; rfl
    rw [hc]
    exact Nat.pow_le_pow_right hAPos (le_maxBag D.bag i)
  let Inv (i : ℕ) (s : ℕ → ℕ) : Prop := Frame start s W ∧
    ∀ j : Fin D.count, j.val < i → ∀ r < a^(D.bag j).card, s (planBagTable p j.val+r) ≤ 1 ∧
      (s (planBagTable p j.val+r) = 1 ↔ initValue G L (D.bag j) a r)
  have below {s} (hf : Frame start s W) : Frame start s (fun i => start 24 ≤ i) := hf.mono (by
    rintro i (⟨v,_,he⟩ | hl) <;> omega)
  have hold {s} (hf : Frame start s W) (v : Local) (hv : v ∉ Local.bag :: initOneLocal) :
    localVal s v = localVal start v :=
    Frame.byLocalZones hf (below hf 24 (by omega)) hv (by have := local_ctorIdx_lt v; omega)
  have keep {i s} (hi : Inv i s) (x : ℕ) : Inv i (updateLocal s .bag x) := by
    have hu := updateLocal_frame s .bag x
    have h24 : s 24 = start 24 := below hi.1 24 (by omega)
    rw [h24] at hu
    have hWU : Frame s (updateLocal s .bag x) W := hu.mono (by
      rintro j ⟨v,hv,he⟩; simp only [List.mem_singleton] at hv; subst v; exact Or.inl ⟨.bag,by decide,he⟩)
    refine ⟨hi.1.trans hWU,fun j hj r hr => ?_⟩
    rw [hu _ (by
      rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; have := planBagTable_start p j.val; omega)]
    exact hi.2 j hj r hr
  have step : ∀ i < D.count, ∀ s, Inv i s → localVal s .bag = i →
      ∃ out t, t ≤ 1000*I^2*p.capacity ∧ HeapExec B initializeBagTable s out t ∧ Inv (i+1) out ∧ localVal out .bag = i := by
    intro i hi s hs hSel
    let fi : Fin D.count := ⟨i,hi⟩
    have hRegs (j : ℕ) (hj : j < 25) : s j = start j := below hs.1 _ (by omega)
    have hsA := hA.transport hRegs (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold hs.1 _ (by decide))
    obtain ⟨out,t,ht,he,ho,hoF⟩ := exec_initializeOneBag h (hf.chainBelow hMlo (below hs.1)) fi hsA hSel
    have hs24 : s 24 = start 24 := hRegs 24 (by decide)
    have hoF' : Frame s out (fun j => localsWritten (s 24) initOneLocal j ∨ initOneZones p i j) := hoF
    have hF : Frame start out W := hs.1.trans (hoF'.mono (by
      rintro j (⟨v,hv,he⟩ | ⟨hl,_⟩ | ⟨hl,_⟩)
      · exact Or.inl ⟨v,List.mem_cons_of_mem _ hv,he.trans (congrArg (·+v.ctorIdx) hs24)⟩
      · exact Or.inr (by omega)
      · have hLo : planBagTable p i ≤ j := hl
        exact Or.inr ((Nat.le_add_right _ _).trans hLo)))
    have hO24 : out 24 = s 24 := he.preservesRegisters 24 (by decide)
    have hBag : localVal out .bag = i := (Frame.byLocalZones hoF' hO24 (v := .bag) (by decide) (by
      rintro (⟨hl,_⟩ | ⟨hl,_⟩)
      · have := local_ctorIdx_lt Local.bag; omega
      · have := local_ctorIdx_lt Local.bag; have := planBagTable_start p i; omega)).trans hSel
    refine ⟨out,t,ht,he,⟨hF,fun j hj r hr => ?_⟩,hBag⟩
    by_cases hE : j = fi
    · subst j
      exact ho r hr
    · have hj' : j.val ≠ i := fun he => hE (Fin.ext he)
      have hDest : planBagTable p j.val+r < p.rank := by
        have hMax := planBagTable_end p j.isLt
        have hR := hr.trans_le (capacity j)
        omega
      have hBound := planBagTable_start p j.val
      rw [hoF' _ (by
        rintro (⟨v,_,he⟩ | ⟨hl,_⟩ | hi)
        · have := local_ctorIdx_lt v; omega
        · exact (not_le_of_gt hDest) hl
        · exact mem_stableTables fi.isLt j.isLt hj' (hr.trans_le (capacity j)) hi)]
      exact hs.2 j (by omega) r hr
  have run := exec_loopRange .bag (.reg 20) initializeBagTable Inv hb (by decide)
    (fun _ _ hs => (below hs.1).spillRoomBelow hSpill) (fun _ _ hs => by
      have he := (below hs.1 20 (by omega)).trans hA.bReg
      exact ⟨⟨by decide,he.trans_le hb⟩,he⟩)
    (fun _ hs => keep hs 0) step (fun j _ _ hs _ => keep hs (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run start ⟨Frame.refl start W,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  change t ≤ D.count*(6+1000*I^2*p.capacity+10+2)+6+5+1 at ht
  rw [show 6+1000*I^2*p.capacity+10+2 = 1000*I^2*p.capacity+18 by omega] at ht
  exact ⟨out,t,ht,he,fun i => ho.2 i i.isLt,ho.1⟩
private theorem SidePassFrame.below {start out : ℕ → ℕ} {p : ArrayPlan} {mark : Bool} {i rows : ℕ}
    (h : SidePassFrame start out p mark i rows) (hp : start 24 = p.heap) :
    Frame start out (fun j => start 24 ≤ j) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hTable := planBagTable_start p i
  apply h.mono
  rintro j (⟨v,_,he⟩ | hz | ht)
  · omega
  · rcases hz with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
  · cases mark <;> change onInterval _ _ _ at ht <;> have := ht.1 <;> omega

private theorem SidePassFrame.keepsLocal {start out : ℕ → ℕ} {p : ArrayPlan} {mark : Bool} {i rows : ℕ}
    (h : SidePassFrame start out p mark i rows) (hp : start 24 = p.heap) (hl : 64 ≤ p.heap)
    {v : Local} (hv : v ∉ sideWrites ++ passLocals) : localVal out v = localVal start v := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hTable := planBagTable_start p i
  have hSpan := local_ctorIdx_lt v
  apply Frame.byLocalZones h (h.below hp 24 (by omega)) hv
  rintro (hz | ht)
  · rcases hz with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
  · cases mark <;> change onInterval _ _ _ at ht <;> have := ht.1 <;> omega

private theorem SidePassFrame.keepsArrays {start out : ℕ → ℕ} {p : ArrayPlan} {mark : Bool} {i rows : ℕ}
    (h : SidePassFrame start out p mark i rows) (hA : ArraysAt p start) (hl : 64 ≤ p.heap) : ArraysAt p out :=
  hA.transport (fun j hj => h.below hA.heap _ (by have := hA.heap; omega)) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.keepsLocal hA.heap hl (by decide))

private theorem SidePassFrame.readActive {start out : ℕ → ℕ} {p : ArrayPlan} {mark : Bool} {i rows : ℕ}
    (h : SidePassFrame start out p mark i rows) (hp : start 24 = p.heap) {j : ℕ} (hj : j < p.bags) :
    out (p.active+j) = start (p.active+j) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hTable := planBagTable_start p i
  apply h
  rintro (⟨v,_,he⟩ | hz | ht)
  · have := local_ctorIdx_lt v; omega
  · rcases hz with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
  · cases mark <;> change onInterval _ _ _ at ht <;> have := ht.1 <;> omega

private theorem SidePassFrame.readTable {start out : ℕ → ℕ} {p : ArrayPlan} {mark : Bool} {i rows : ℕ}
    (h : SidePassFrame start out p mark i rows) (hp : start 24 = p.heap) {j r : ℕ}
    (hj : j < p.bags) (hr : r < p.capacity)
    (hno : mark = false → ¬ onInterval (planBagTable p i) rows (planBagTable p j+r)) :
    out (planBagTable p j+r) = start (planBagTable p j+r) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hl := planBagTable_start p j
  have hh := planBagTable_end p hj
  apply h
  rintro (⟨v,_,he⟩ | hz | ht)
  · have := local_ctorIdx_lt v; omega
  · rcases hz with ⟨hl,_⟩ | ⟨hl,_⟩ <;> omega
  · cases mark with
    | false => exact hno rfl ht
    | true => have hLo : p.msg ≤ planBagTable p j+r := ht.1; omega

private def clearMessage : HeapStmt := loopRange .scan (getLocal .capacity) (setIndex (getLocal .messageBase) (getLocal .scan) (.lit 0))

private theorem exec_clearMessage {p : ArrayPlan} {B : ℕ} {m : ℕ → ℕ}
    (h : ArraysAt p m) (hL : 64 ≤ p.heap) (hB : p.stop ≤ B) :
    ∃ s t, t ≤ 34*p.capacity+15 ∧ HeapExec B clearMessage m s t ∧ ArraysAt p s ∧
      (∀ j < p.capacity, s (p.msg+j) = 0) ∧ Frame m s (scratchWrites (m 24) [.scan] p.msg p.capacity) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hd : m 24 = p.heap := h.heap
  have hr : SpillRoom B m := ⟨by omega,by omega⟩
  have hpB : p.capacity ≤ B := by omega
  have hmL : m 24+64 ≤ p.msg := by omega
  obtain ⟨s,t,ht,he,h0,_,hf⟩ := exec_fillLocalArray .scan .messageBase (getLocal .capacity) p.capacity p.msg 0
    hr (by decide) h.msg hmL (by omega) (Nat.zero_le _) (by decide) (fun s hS => by
      have hc : localVal s .capacity = p.capacity := (hS.scratchLocal hr.1 hmL (by decide)).trans h.cap
      exact ⟨getLocal_bounds (hS.scratchRoom hr hmL) (hc.trans_le hpB),hc⟩)
  change t ≤ p.capacity*(9+25)+9+6 at ht
  refine ⟨s,t,by omega,he,h.transport (he.preservesRegisters) ?_,h0,hf⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hf.scratchLocal hr.1 hmL (by decide)

private theorem HeapExec.prependSide {B : ℕ} {start mid out : ℕ → ℕ} {t u : ℕ} {own other : Local} {mark : Bool}
    {tail : List HeapStmt}
    (h : HeapExec B (.seq (sideSetup own other) (loopRange .row (getLocal .stateCount) (messageRow mark))) start mid t)
    (h' : HeapExec B (heapSequence tail) mid out u) :
    HeapExec B (heapSequence ([setLocal .bag (getLocal own),prepareBag,bagMask (getLocal other),
      loopRange .row (getLocal .stateCount) (messageRow mark)] ++ tail)) start out (t+u) := by
  cases h with
  | seq hs ht =>
    cases hs with
    | seq hSet hs =>
      cases hs with
      | seq hP hB =>
        simpa only [Nat.add_assoc,List.cons_append, List.nil_append, heapSequence] using hSet.seq (hP.seq (hB.seq (ht.seq h')))
private theorem bagCount_le_capacity {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m : ℕ → ℕ} (h : DecodedLayout G L D m) (i : Fin D.count) :
    m 19^(D.bag i).card ≤ (layoutPlan G L D).capacity := by
  rw [(layoutPlan_from_decoded h).2.2.2,(decoded_bounds h).2.2.2.2.1]
  exact Nat.pow_le_pow_right (decoded_bounds h).1 (le_maxBag D.bag i)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
private theorem exec_removeOneLeaf {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) {S : Finset (Fin D.count)}
    {P : ∀ i, Finset (BagState L (D.bag i))}
    (hD : DPStored (G := G) (D := D) (layoutPlan G L D) (m 19) start S P) (hS : 1 < S.card) :
    let p := layoutPlan G L D
    let a := m 19
    let I := inputCost (instanceWords G L D)+1
    ∃ (out : ℕ → ℕ) (t : ℕ) (l q : Fin D.count), t ≤ 4000*I^2*p.capacity ∧
      HeapExec (programBound G L D) removeLeaf start out t ∧
      leafEdge D.tree.graph S l q ∧ DPStored (G := G) (D := D) p a out (S.erase l) (eliminateTable l q P) ∧
      Frame start out (fun j => start 24 ≤ j) := by
  let p := layoutPlan G L D
  let a := m 19
  let B := programBound G L D
  let I := inputCost (instanceWords G L D)+1
  have hcap (i : Fin D.count) : a^(D.bag i).card ≤ p.capacity := bagCount_le_capacity h i
  have hApos : 0 < a := (decoded_bounds h).1
  have hAL (v : Fin n) : (L v).card ≤ a := (decoded_bounds h).2.2.2.2.2 v
  have hCapPos : 0 < p.capacity := (pow_pos hApos (maxBag D.bag)).trans_eq (by change m 19 ^ maxBag D.bag = p.capacity; rw [h.radix]; rfl)
  have hB := layoutPlan_stop G L D
  change p.stop ≤ B at hB
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hMS := decodedWords_end h
  have hML : 64 ≤ m 24 := by omega
  have hS24 : start 24 = m 24 := hf 24 (by omega)
  have hHeap : start 24 = p.heap := hD.arrays.heap
  have hHL : 64 ≤ p.heap := by omega
  have hSL : 64 ≤ start 24 := by omega
  have hDb : D.count = p.bags := rfl
  have hbB : D.count ≤ B := by omega
  have h1B : 1 ≤ B := by omega
  obtain ⟨mid,tl,l,q,htl,hl,hEdge,hL,hQ,hF⟩ := exec_decodedFindLeaf h hf hD hS
  have hMidF : Frame start mid (fun j => start 24 ≤ j) := hF.belowLocal
  have hMid := hf.chainBelow hML hMidF
  have hMidA : ArraysAt p mid := hD.arrays.transport (hl.preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hF.keepsLocal hSL (by decide))
  have hMid24 : mid 24 = p.heap := hMidA.heap
  have hMidLo : 64 ≤ mid 24 := by omega
  have hLlt := l.isLt
  have hQlt := q.isLt
  have hneq : l ≠ q := hEdge.2.2.1.ne
  have keepMid (r : ℕ) (hr : p.heap+64 ≤ r) : mid r = start r := hF _ (by
    rintro ⟨v,_,he⟩; have := local_ctorIdx_lt v; omega)
  obtain ⟨zero,tz,htz,hz,hZA,hZero,hZF⟩ := exec_clearMessage hMidA hHL hB
  have hZeroF : Frame mid zero (fun j => mid 24 ≤ j) := hZF.scratchBelow (by omega)
  have hZeroInput := hMid.chainBelow hML (by rwa [show mid 24 = m 24 from hMid24.trans (hHeap.symm.trans hS24)] at hZeroF)
  have hZero24 : zero 24 = p.heap := hZA.heap
  have hZL : localVal zero .leaf = l.val := (hZF.scratchLocal hMidLo (by omega) (by decide)).trans hL
  have hZQ : localVal zero .parent = q.val := (hZF.scratchLocal hMidLo (by omega) (by decide)).trans hQ
  have hZRemain : localVal zero .remaining = S.card := (hZF.scratchLocal hMidLo (by omega) (by decide)).trans
    ((hF.keepsLocal hSL (by decide)).trans hD.remaining)
  have keepZero (r : ℕ) (hr : p.heap+64 ≤ r) (hi : r < p.msg) : zero r = start r :=
    (hZF.memLocal (by omega) (by intro h; have := h.1; omega)).trans (keepMid r hr)
  have tableZero (i : Fin D.count) (r : ℕ) (hr : r < a^(D.bag i).card) :
      zero (planBagTable p i.val+r) = start (planBagTable p i.val+r) := by
    have hr' := hr.trans_le (hcap i)
    have hLo := planBagTable_start p i.val
    have hHi := planBagTable_end p i.isLt
    exact keepZero _ (by omega) (by omega)
  have hLeafTable (r : ℕ) (hr : r < a^(D.bag l).card) := (hD.tables l hEdge.1 r hr).1
  obtain ⟨mark,tm,htm,hm,hMarkContent,hMarkF⟩ := exec_sidePass h hZeroInput l q hZL hZQ (by decide) hZA true
    (fun r hr => (hZero r hr).trans_le (Nat.zero_le _))
    (fun r hr => (tableZero l r hr).trans_le (hLeafTable r hr))
  have hfM : SidePassFrame zero mark p true l.val (a^(D.bag l).card) := hMarkF
  have hMA := hfM.keepsArrays hZA hHL
  have hMark24 : mark 24 = p.heap := hMA.heap
  have hzBelow := hfM.below hZA.heap
  have hMarkInput := hZeroInput.chainBelow hML (by rwa [hZA.heap,← hHeap,hS24] at hzBelow)
  have hMLf : localVal mark .leaf = l.val := (hfM.keepsLocal hZA.heap hHL (by decide)).trans hZL
  have hMP : localVal mark .parent = q.val := (hfM.keepsLocal hZA.heap hHL (by decide)).trans hZQ
  have tableMark (i : Fin D.count) (r : ℕ) (hr : r < a^(D.bag i).card) :
      mark (planBagTable p i.val+r) = start (planBagTable p i.val+r) :=
    (hfM.readTable hZA.heap i.isLt (hr.trans_le (hcap i)) (fun hn => (Bool.noConfusion hn : False).elim)).trans (tableZero i r hr)
  have msgMark (r : ℕ) (hr : r < p.capacity) :
      mark (p.msg+r) = 1 ↔ ∃ f ∈ P l, maskedKey a (maskTerms (D.bag l) (D.bag q) (stateDigits f)) = r :=
    projectedMessage hApos hAL hZero (fun y hy => by rw [tableZero l y hy]; exact (hD.tables l hEdge.1 y hy).2) hMarkContent r hr
  have msgBit (r : ℕ) (hr : r < p.capacity) : mark (p.msg+r) ≤ 1 := (hMarkContent.1 r hr).1
  have hParentTable (r : ℕ) (hr : r < a^(D.bag q).card) := (hD.tables q hEdge.2.1 r hr).1
  obtain ⟨cut,tc,htc,hCut,hCutContent,hCutF⟩ := exec_sidePass h hMarkInput q l hMP hMLf (by decide) hMA false
    msgBit (fun r hr => (tableMark q r hr).trans_le (hParentTable r hr))
  have hfCut : SidePassFrame mark cut p false q.val (a^(D.bag q).card) := hCutF
  have hCA := hfCut.keepsArrays hMA hHL
  have hCut24 : cut 24 = p.heap := hCA.heap
  have hCRoom : SpillRoom B cut := ⟨by omega,by omega⟩
  have hCL : localVal cut .leaf = l.val := (hfCut.keepsLocal hMA.heap hHL (by decide)).trans hMLf
  have hRemain : localVal cut .remaining = S.card := (hfCut.keepsLocal hMA.heap hHL (by decide)).trans
    ((hfM.keepsLocal hZA.heap hHL (by decide)).trans hZRemain)
  have hSCount : S.card ≤ D.count := by simpa using Finset.card_le_univ S
  let off := Function.update cut (p.active+l.val) 0
  have heOff : HeapExec B (setIndex (getLocal .activeBase) (getLocal .leaf) (.lit 0)) cut off 11 :=
    exec_setIndex_local hCRoom hCA.active hCL (by omega) (by omega) (Nat.zero_le _) (by decide) rfl
  have hOffFrame : Frame cut off (fun j => cut 24 ≤ j) :=
    fun i hi => Function.update_of_ne (by omega) ..
  have hOff24 : off 24 = p.heap := (heOff.preservesRegisters 24 (by decide)).trans hCut24
  have hORoom : SpillRoom B off := hOffFrame.spillRoomBelow hCRoom
  have locOff (v : Local) : localVal off v = localVal cut v := by
    unfold localVal
    rw [hOff24,hCut24]
    exact Function.update_of_ne (by have := local_ctorIdx_lt v; omega) ..
  have hRoff : localVal off .remaining = S.card := (locOff .remaining).trans hRemain
  let out := updateLocal off .remaining (S.card-1)
  have heOut : HeapExec B (decLocal .remaining) off out 10 := by
    have he := decLocal_exec hORoom (hRoff.trans_le (hSCount.trans hbB)) h1B
    rwa [hRoff] at he
  have hTail := heOff.seq (heOut.seq HeapExec.nop)
  have hApply := HeapExec.prependSide (own := .parent) (other := .leaf) (mark := false)
    (tail := [setIndex (getLocal .activeBase) (getLocal .leaf) (.lit 0), decLocal .remaining]) hCut hTail
  have hMark := HeapExec.prependSide (own := .leaf) (other := .parent) (mark := true)
    (tail := [setLocal .bag (getLocal .parent),prepareBag,bagMask (getLocal .leaf),
      loopRange .row (getLocal .stateCount) (messageRow false),
      setIndex (getLocal .activeBase) (getLocal .leaf) (.lit 0),decLocal .remaining]) hm hApply
  have hBranch : TestAllowed B mid (.reg 20 .-. getLocal .leaf) :=
    ⟨⟨⟨by decide,hMidA.bReg.trans_le hbB⟩,getLocal_bounds (hMidF.spillRoomBelow ⟨hSL,by omega⟩) (hL.trans_le (by omega))⟩,by decide⟩
  have hTrue : (AddrExpr.reg 20 .-. getLocal .leaf).eval mid ≠ 0 := by
    change mid 20-localVal mid .leaf ≠ 0
    rw [hMidA.bReg,hL]
    omega
  have hExec := hl.seq ((HeapExec.branch_true (no := setLocal .remaining (.lit 0)) hBranch hTrue
    (hz.seq hMark)).seq HeapExec.nop)
  have hfPrefix : Frame start cut (fun j => start 24 ≤ j) := (((hMidF.chainBelow hSL hZeroF).chainBelow hSL
    (hfM.below hZA.heap)).chainBelow hSL (hfCut.below hMA.heap))
  have ho : Frame start out (fun j => start 24 ≤ j) :=
    (hfPrefix.chainBelow hSL hOffFrame).chainBelow hSL (updateLocal_frame off .remaining (S.card-1)).belowLocal
  have hOutPres (v : Local) (hv : v ≠ .remaining) : localVal out v = localVal cut v :=
    (localVal_update_ne hORoom.1 hv).trans (locOff v)
  have hOA := hCA.transport ((heOff.seq heOut).preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hOutPres _ (by decide))
  have hOutAct (i : Fin D.count) : out (p.active+i.val) = if i ∈ S.erase l then 1 else 0 := by
    have hF : out (p.active+i.val) = off (p.active+i.val) := by
      change updateLocal off .remaining (S.card-1) (p.active+i.val) = _
      exact updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.remaining; omega)
    rw [hF]
    by_cases hi : i=l
    · subst i
      rw [if_neg (Finset.notMem_erase l S)]
      exact Function.update_self (p.active+l.val) 0 cut
    · have hc : off (p.active+i.val) = cut (p.active+i.val) := Function.update_of_ne (by
        intro e; exact hi (Fin.ext (Nat.add_left_cancel e))) ..
      rw [hc, hfCut.readActive hMA.heap i.isLt, hfM.readActive hZA.heap i.isLt]
      have hz : zero (p.active+i.val) = start (p.active+i.val) := keepZero _ (by omega) (by have := i.isLt; omega)
      rw [hz,hD.active]
      simp [Finset.mem_erase,hi]
  have outTable (i : Fin D.count) (r : ℕ) (hr : r < a^(D.bag i).card) :
      out (planBagTable p i.val+r) = cut (planBagTable p i.val+r) := by
    have hi := planBagTable_start p i.val
    have hAddr : p.active+l.val < planBagTable p i.val+r := by omega
    change updateLocal off .remaining (S.card-1) (planBagTable p i.val+r) = _
    rw [updateLocal_apply_of_ne (by have := local_ctorIdx_lt Local.remaining; omega)]
    exact Function.update_of_ne (by omega) ..
  refine ⟨out,_,l,q,?_,hExec,hEdge,⟨hOA,?_,hOutAct,?_,tree_erase_leaf hD.tree hEdge,
    (feasible_eliminateTable hEdge P).symm.trans hD.feasibility⟩,ho⟩
  · change tl+(6+1+(tz+(tm+(tc+(11+(10+0)))))+1+0) ≤ 4000*I^2*p.capacity
    change tz ≤ 34*p.capacity+15 at htz
    change tm ≤ 1000*I^2*p.capacity at htm
    change tc ≤ 1000*I^2*p.capacity at htc
    have hSz := graphSize_le_input G L D
    have hLin := inputLength_le (instanceWords G L D)
    have hD' : D.count ≤ I := by dsimp [I]; omega
    have htime := Nat.mul_le_mul hD' (show 100*D.count+200 ≤ 100*I+200 by omega)
    have hI1 : 1 ≤ I := by dsimp [I]; omega
    have hIP : I ≤ I^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hI1
    have hI2 : 1 ≤ I^2 := hI1.trans hIP
    have hL' : tl+15+30 ≤ 375*I^2 := by nlinarith only [htl,htime,hIP,hI2]
    have hC' : 375*I^2 ≤ (375*I^2)*p.capacity := Nat.le_mul_of_pos_right _ hCapPos
    have hCC : 34*p.capacity ≤ (34*I^2)*p.capacity := Nat.mul_le_mul_right _ (by omega)
    have hM : (375*I^2)*p.capacity+(34*I^2)*p.capacity+1000*I^2*p.capacity+1000*I^2*p.capacity ≤ 4000*I^2*p.capacity := by
      calc
        _ = 2409*I^2*p.capacity := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2409 ≤ 4000))
    omega
  · rw [Finset.card_erase_of_mem hEdge.1]
    exact localVal_update_self hORoom.1
  · intro i hi r hr
    rw [outTable i r hr]
    by_cases he : i=q
    · subst i
      refine ⟨(hCutContent.2 r hr).1,?_⟩
      exact updateMessageRow hApos hAL (hcap q) hr msgMark (by
        rw [tableMark q r hr]; exact (hD.tables q hEdge.2.1 r hr).2) hCutContent
    · have hn : ¬ onInterval (planBagTable p q.val) (a^(D.bag q).card) (planBagTable p i.val+r) := by
        rintro ⟨hlo,hhi⟩
        exact mem_stableTables q.isLt i.isLt (fun he' => he (Fin.ext he')) (hr.trans_le (hcap i))
          ⟨hlo, hhi.trans_le (Nat.add_le_add_left (hcap q) _)⟩
      rw [hfCut.readTable hMA.heap i.isLt (hr.trans_le (hcap i)) (fun _ => hn),tableMark i r hr,eliminateTable_of_ne he]
      exact hD.tables i (Finset.mem_erase.mp hi).2 r hr
private def finishDP : HeapStmt := .seq (setLocal .answer (.lit 0)) <|
  loopRange .bag (.reg 20) (.branch (atIndex (getLocal .activeBase) (getLocal .bag)) (.seq prepareBag acceptRows) .nop)

private def scanAnswerWrites : List Local := [.answer,.bag,.row] ++ prepareWrites

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem exec_finishDP {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)}
    {D : TreeData n} {m start : ℕ → ℕ} (h : DecodedLayout G L D m)
    (hf : Frame m start (fun j => m 24 ≤ j)) {S : Finset (Fin D.count)}
    {P : ∀ i, Finset (BagState L (D.bag i))}
    (hD : DPStored (G := G) (D := D) (layoutPlan G L D) (m 19) start S P) (hS : S.card ≤ 1) :
    let p := layoutPlan G L D
    let I := inputCost (instanceWords G L D)+1
    ∃ out t, t ≤ D.count*(500*I^2*p.capacity+18)+17 ∧
      HeapExec (programBound G L D) finishDP start out t ∧
      localVal out .answer ≤ 1 ∧ (localVal out .answer = 1 ↔ listColorable G L) := by
  let p := layoutPlan G L D
  let a := m 19
  let B := programBound G L D
  let I := inputCost (instanceWords G L D)+1
  let W := scratchWrites (start 24) scanAnswerWrites p.rank p.vertices
  let Hit (i : ℕ) := ∃ j ∈ S, j.val < i ∧ (P j).Nonempty
  let Inv (i : ℕ) (s : ℕ → ℕ) : Prop := Frame start s W ∧ localVal s .answer ≤ 1 ∧
    (localVal s .answer = 1 ↔ Hit i)
  have hB := layoutPlan_stop G L D
  change p.stop ≤ B at hB
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hM := decodedWords_end h
  have hMlo : 64 ≤ m 24 := by omega
  have hS24 : start 24 = m 24 := hf 24 (by omega)
  have hP24 : start 24 = p.heap := hD.arrays.heap
  have hL : 64 ≤ start 24 := by omega
  have hRlo : start 24+64 ≤ p.rank := by omega
  have hDb : D.count = p.bags := rfl
  have hNb : n = p.vertices := rfl
  have hCount : D.count ≤ B := by omega
  have hOne : 1 ≤ B := by omega
  have hr : SpillRoom B start := ⟨hL,by omega⟩
  have hAPos : 0 < a := (decoded_bounds h).1
  have hAL (v : Fin n) : (L v).card ≤ a := (decoded_bounds h).2.2.2.2.2 v
  have hcPos : 0 < p.capacity := ((pow_pos hAPos (maxBag D.bag))).trans_eq (by change m 19 ^ maxBag D.bag = p.capacity; rw [h.radix]; rfl)
  have hlength := graphSize_le_input G L D
  have hSize := inputLength_le (instanceWords G L D)
  have hnI : n ≤ I := by dsimp [I]; omega
  have hbI : D.count ≤ I := by dsimp [I]; omega
  have haI : a ≤ I := (decoded_bounds h).2.2.1
  have hIB : I ≤ B := by
    have hMax := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    exact (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hMax
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hIP : I ≤ I^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hI1
  have hI2 : 1 ≤ I^2 := hI1.trans hIP
  have below {s} (hs : Frame start s W) : Frame start s (fun j => start 24 ≤ j) := hs.scratchBelow (by omega)
  have room {s} (hs : Frame start s W) : SpillRoom B s := (below hs).spillRoomBelow hr
  have keep {s} (hs : Frame start s W) (v : Local) (hv : v ∉ scanAnswerWrites) : localVal s v = localVal start v :=
    hs.scratchLocal hL hRlo hv
  have hv {s} (hs : Frame start s W) {j : ℕ} (hj : p.heap+64 ≤ j) (hj' : j < p.rank) : s j = start j :=
    hs.memLocal (by omega) (fun h => (not_le_of_gt hj') h.1)
  have keepInv {s i} (hs : Inv i s) (x : ℕ) : Inv i (updateLocal s .bag x) := by
    refine ⟨hs.1.addScratchLocal hL (by omega) (by decide) x,?_⟩
    rw [localVal_update_ne (room hs.1).1 (by decide : Local.answer ≠ Local.bag)]; exact hs.2
  let body := HeapStmt.branch (atIndex (getLocal .activeBase) (getLocal .bag)) (.seq prepareBag acceptRows) .nop
  have step : ∀ i < D.count, ∀ s, Inv i s → localVal s .bag = i →
      ∃ out t, t ≤ 500*I^2*p.capacity ∧ HeapExec B body s out t ∧ Inv (i+1) out ∧ localVal out .bag = i := by
    intro i hi s hs hsBag
    let j : Fin D.count := ⟨i,hi⟩
    have hregs (j₀ : ℕ) (hj₀ : j₀ < 25) : s j₀ = start j₀ := below hs.1 _ (by omega)
    have hsA := hD.arrays.transport hregs (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep hs.1 _ (by decide))
    have hBitEq : s (p.active+i) = if j ∈ S then 1 else 0 := (hv hs.1 (by omega) (by omega)).trans (hD.active j)
    have hbit : s (p.active+i) ≤ 1 := by rw [hBitEq]; split; exact le_rfl; exact Nat.zero_le _
    have ha : localVal s .activeBase = p.active := hsA.active
    have hG := localIndex_bounds (r := .activeBase) (v := .bag) (base := p.active) (idx := i) (room hs.1) ha hsBag (by omega) (by omega) rfl (hbit.trans hOne)
    have hOk : TestAllowed B s (atIndex (getLocal .activeBase) (getLocal .bag)) := ⟨hG.1, by decide⟩
    by_cases hj : j ∈ S
    · let table := planBagTable p i
      let C := a^(D.bag j).card
      have hCap : C ≤ p.capacity := bagCount_le_capacity h j
      have hTableEnd : table+C ≤ p.msg := by have hT := planBagTable_end p hi; omega
      have hTableLo : p.heap+64 ≤ table := by have := planBagTable_start p i; omega
      have hInitial := hf.chainBelow hMlo (below hs.1)
      obtain ⟨ptr,hBag⟩ := decoded_bag_header h j hInitial hsBag
      have hs19 : s 19 = a := hInitial _ (by omega)
      obtain ⟨u,tu,htu,heU,hPrep,hUf⟩ := exec_prepareBag (room hs.1) hsA hBag hB (hs19.trans_le (haI.trans hIB))
      have hs24 : s 24 = start 24 := hregs 24 (by decide)
      have u24 : u 24 = s 24 := heU.preservesRegisters 24 (by decide)
      have hsRB : s 24+64 ≤ p.rank := by omega
      have huF : Frame s u (scratchWrites (s 24) prepareWrites p.rank (verticesOf (D.bag j)).length) := hUf
      have hfU : Frame start u W := hs.1.trans (huF.mono (by
        rintro q (⟨v,hv,he⟩ | ⟨hl,hh⟩)
        · exact Or.inl ⟨v,List.mem_append_right _ hv,he.trans (congrArg (·+v.ctorIdx) hs24)⟩
        · have hLen : (verticesOf (D.bag j)).length ≤ p.vertices := hBag.len_le
          exact Or.inr ⟨hl,by omega⟩))
      have huA := hUf.scratchLocal (room hs.1).1 hsRB (v := .answer) (by decide)
      have huB := hUf.scratchLocal (room hs.1).1 hsRB (v := .bag) (by decide)
      have hLsz : (verticesOf (D.bag j)).length = (D.bag j).card := by simp [verticesOf]
      have hState : localVal u .stateCount = C := by
        rw [hPrep.stateCount,heU.preservesRegisters 19 (by decide),hs19,hLsz]
      have hRead (r : ℕ) (hr : r < C) : u (table+r) = start (table+r) := hv hfU (by omega) (by omega)
      have hTbl : localVal u .tablePtr = table := hPrep.tablePtr
      obtain ⟨out,t,ht,he,hBit,hAns,hF⟩ := exec_acceptRows (ptr := table) (room hfU) hState hTbl
        (by omega) (by omega) (huA.trans_le hs.2.1) (fun r hr => (hRead r hr).trans_le (hD.tables j hj r hr).1)
      have hfO : Frame start out W := hfU.trans (hF.mono (by
        rintro q ⟨v,hv,he⟩
        refine Or.inl ⟨v, ?_,he.trans (congrArg (·+v.ctorIdx) (u24.trans hs24))⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl <;> decide))
      have hHere : (∃ r < C, u (table+r) = 1) ↔ (P j).Nonempty := by
        constructor
        · rintro ⟨r,hr,hb⟩
          obtain ⟨f,hf,_⟩ := (hD.tables j hj r hr).2.mp ((hRead r hr).symm.trans hb)
          exact ⟨f,hf⟩
        · rintro ⟨f,hf⟩
          have hr : stateAddress a f < C := stateAddress_lt hAPos (fun v _ => hAL v) f
          exact ⟨_,hr,(hRead _ hr).trans ((hD.tables j hj _ hr).2.mpr ⟨f,hf,rfl⟩)⟩
      have hHit : Hit i ∨ (P j).Nonempty ↔ Hit (i+1) := by
        constructor
        · rintro (⟨y,hy,hl,hP⟩ | hP)
          · exact ⟨y,hy,by omega,hP⟩
          · exact ⟨j,hj,by change i < (i+1); omega,hP⟩
        · rintro ⟨y,hy,hyi,hP⟩
          by_cases he : y=j
          · exact Or.inr (he ▸ hP)
          · have hv : y.val ≠ i := fun h => he (Fin.ext h)
            exact Or.inl ⟨y,hy,by omega,hP⟩
      have hRun := HeapExec.branch_true (no := HeapStmt.nop) hOk (hG.2.trans_ne (by rw [hBitEq,if_pos hj]; decide)) (heU.seq he)
      refine ⟨out,_,?_,hRun,⟨hfO,hBit,?_⟩,((hF.keepsLocal (room hfU).1 (by decide)).trans huB).trans hsBag⟩
      · change 10+1+(tu+t)+1 ≤ _
        change tu ≤ (verticesOf (D.bag j)).length*(29*s 19+100)+30*i+130 at htu
        rw [hs19,hLsz] at htu
        have hN : (D.bag j).card ≤ n := by simpa using Finset.card_le_univ (D.bag j)
        have hi' : i ≤ I := by omega
        have hT := Nat.mul_le_mul (hN.trans hnI) (show 29*a+100 ≤ 29*I+100 by omega)
        have h0 : tu+27 ≤ 340*I^2 := by nlinarith only [htu,hT,hi',hIP,hI2]
        have h1 := Nat.le_mul_of_pos_right (340*I^2) hcPos
        have h2 : 38*C ≤ (38*I^2)*p.capacity := (Nat.mul_le_mul_left _ hCap).trans (Nat.mul_le_mul_right _ (by omega))
        have h3 : (340*I^2)*p.capacity+(38*I^2)*p.capacity ≤ 500*I^2*p.capacity := by
          calc
            _ = 378*I^2*p.capacity := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 378 ≤ 500))
        omega
      · rw [hAns,huA,hs.2.2,hHere]
        exact hHit
    · have he : (atIndex (getLocal .activeBase) (getLocal .bag)).eval s = 0 := hG.2.trans (by rw [hBitEq,if_neg hj])
      refine ⟨s,_,by change 11 ≤ 500*I^2*p.capacity; exact (by decide : 11 ≤ 500).trans ((Nat.le_mul_of_pos_right _ hI2).trans (Nat.le_mul_of_pos_right _ hcPos)), .branch_false hOk he .nop,⟨hs.1,hs.2.1,?_⟩,hsBag⟩
      rw [hs.2.2]
      constructor
      · rintro ⟨y,hy,hlt,hP⟩; exact ⟨y,hy,by omega,hP⟩
      · rintro ⟨y,hy,hlt,hP⟩
        have hne : y.val ≠ i := fun he => hj ((Fin.ext (b := j) he) ▸ hy)
        exact ⟨y,hy,by omega,hP⟩
  let init := updateLocal start .answer 0
  have eInit := exec_setLocal_bit (dest := .answer) hr (Nat.zero_le B)
  have hi : Inv 0 init := by
    have hAns : localVal init .answer = 0 := localVal_update_self hr.1
    exact ⟨(Frame.refl start W).addScratchLocal hL (by omega) (by decide) 0,hAns.trans_le (Nat.zero_le 1),by simp [hAns,Hit]⟩
  have run := exec_loopRange .bag (.reg 20) body Inv hCount (by decide)
    (fun _ _ h => room h.1) (fun _ _ h => by
      have he := ((below h.1) 20 (by omega)).trans hD.arrays.bReg
      exact ⟨⟨by decide,he.trans_le hCount⟩,he⟩)
    (fun _ hs => keepInv hs 0) step (fun j _ _ hs _ => keepInv hs (j+1))
  obtain ⟨out,t,ht,he,ho,_⟩ := run init hi
  have hNonempty : S.Nonempty := by
    obtain ⟨v⟩ := hD.tree.connected.nonempty
    exact ⟨v.val,v.property⟩
  refine ⟨out,5+t,?_,eInit.seq he,ho.2.1,?_⟩
  · change t ≤ D.count*(6+500*I^2*p.capacity+10+2)+6+5+1 at ht
    rw [show 6+500*I^2*p.capacity+10+2 = 500*I^2*p.capacity+18 by omega] at ht
    change 5+t ≤ D.count*(500*I^2*p.capacity+18)+17
    omega
  · rw [ho.2.2, ← hD.feasibility,feasibleTable_single_scan hS hNonempty]
    constructor
    · rintro ⟨i,hi,_,hP⟩; exact ⟨i,hi,hP⟩
    · rintro ⟨i,hi,hP⟩; exact ⟨i,hi,i.isLt,hP⟩
private theorem HeapExec.finishSequence {B : ℕ} {start out : ℕ → ℕ} {t : ℕ}
    (h : HeapExec B finishDP start out t) :
    HeapExec B (heapSequence [setLocal .answer (.lit 0),
      loopRange .bag (.reg 20) (.branch (atIndex (getLocal .activeBase) (getLocal .bag)) (.seq prepareBag acceptRows) .nop)]) start out t := by
  cases h with
  | seq h₁ h₂ =>
    have he := h₁.seq (h₂.seq HeapExec.nop)
    rw [Nat.add_zero] at he
    exact he

private theorem fullTree_isTree {n : ℕ} {D : TreeData n} {G : GraphInput n} (hD : D.valid G) :
    (D.tree.graph.induce ((Finset.univ : Finset (Fin D.count)) : Set (Fin D.count))).IsTree := by
  rw [Finset.coe_univ]
  exact D.tree.graph.induceUnivIso.isTree_iff.mpr hD.1

private theorem fullTables_feasible {n k : ℕ} {G : GraphInput n} {L : Fin n → Finset (Fin k)} {D : TreeData n}
    (hD : D.valid G) : feasibleTable (T := D.tree.graph) Finset.univ (fun i => localTable G L (D.bag i)) ↔ listColorable G L :=
  (decideTables_correct D.tree D.count Finset.univ (by simp) (fullTree_isTree hD) _).symm.trans (listColoringDP_correct G L D hD)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
private theorem exec_dpHeap {n k : ℕ} (G : GraphInput n) (L : Fin n → Finset (Fin k)) (D : TreeData n)
    (hD : D.valid G) (m : ℕ → ℕ) (h : DecodedLayout G L D m) :
    ∃ out t, t ≤ 8000 * dpSteps G L D ∧
      HeapExec (programBound G L D) dpHeap m out t ∧
      localVal out .answer ≤ 1 ∧ (localVal out .answer = 1 ↔ listColorable G L) := by
  let p := layoutPlan G L D
  let a := m 19
  let B := programBound G L D
  let I := inputCost (instanceWords G L D)+1
  let C := I^2*p.capacity
  have hB := layoutPlan_stop G L D
  change p.stop ≤ B at hB
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := p.ranges
  have hDk := decoded_bounds h
  have hN := graphSize_le_input G L D
  have hLen := inputLength_le (instanceWords G L D)
  have hM := decodedWords_end h
  have hML : 64 ≤ m 24 := by omega
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hIP : I ≤ I^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hI1
  have hI2 : 1 ≤ I^2 := hI1.trans hIP
  have hID : D.count ≤ I := by dsimp [I]; omega
  have hIN : n ≤ I := by dsimp [I]; omega
  have hIa : a ≤ I := hDk.2.2.1
  have hI23 : m 23 ≤ I := hDk.2.2.2.1.trans hIN
  obtain ⟨hP24,hP16,hP20,hCap⟩ := layoutPlan_from_decoded h
  have hPC : 0 < p.capacity := (pow_pos hDk.1 (m 23)).trans_eq hCap.symm
  have hC1 : 1 ≤ C := Nat.mul_pos hI2 hPC
  have hCI : 1 ≤ I*C := Nat.mul_pos hI1 hC1
  have hDb : D.count = p.bags := rfl
  have hIB : I ≤ B := by
    have hh := (le_max_right _ _).trans (dpSpaceLimit_base (instanceWords G L D) (dpMachine.len+64))
    exact (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hh
  have hDbB : D.count ≤ B := hID.trans hIB
  obtain ⟨s,ts,hts,heS,hsA,hsRemain,hsAll,hsF⟩ := exec_allocateTables p hP24 hP16 hP20 hCap hDk.1
    (hIa.trans hIB) (hI23.trans hIB) (hML.trans_eq hP24) hB
  have hsFrame : Frame m s (fun j => m 24 ≤ j) := by rw [hP24]; exact hsF
  obtain ⟨z,tz,htz,heZ,hZtables,hZinit⟩ := exec_initializeAllBags h hsFrame hsA
  have hs24 : s 24 = p.heap := hsA.heap
  have hPL : 64 ≤ p.heap := hML.trans_eq hP24
  have hsLo : 64 ≤ s 24 := hPL.trans_eq hs24.symm
  have hfZ : Frame s z (initAllWrites p (s 24)) := hZinit
  have hZbelow : Frame s z (fun j => s 24 ≤ j) := hfZ.mono (by
    rintro j (⟨v,_,he⟩ | hl)
    · omega
    · change p.table ≤ j at hl
      omega)
  have hz24 : z 24 = s 24 := heZ.preservesRegisters 24 (by decide)
  have hzInput := hsFrame.chainBelow hML hZbelow
  have hZkeep (v : Local) (hv : v ∉ .bag :: initOneLocal) : localVal z v = localVal s v :=
    Frame.byLocalZones (Q := fun j => p.table ≤ j) hfZ hz24 hv (by
      have := local_ctorIdx_lt v
      omega)
  have hZA : ArraysAt p z := hsA.transport (heZ.preservesRegisters) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hZkeep _ (by decide))
  have initStored : DPStored (G := G) (D := D) p a z Finset.univ (fun i => localTable G L (D.bag i)) := by
    refine ⟨hZA,?_,?_,?_,fullTree_isTree hD,fullTables_feasible hD⟩
    · exact (hZkeep .remaining (by decide)).trans (hsRemain.trans (by simp [p,layoutPlan]))
    · intro i
      have hs : z (p.active+i.val) = s (p.active+i.val) := by
        apply hfZ
        rintro (⟨v,_,he⟩ | hl)
        · have := local_ctorIdx_lt v; omega
        · change p.table ≤ p.active + i.val at hl
          have := i.isLt
          omega
      simpa using hs.trans (hsAll i.val (hDb ▸ i.isLt))
    · intro i _ r hr
      exact hZtables i r hr
  let Inv (u : ℕ → ℕ) : Prop := Frame m u (fun j => m 24 ≤ j) ∧
    ∃ (S : Finset (Fin D.count)) (P : ∀ i, Finset (BagState L (D.bag i))), DPStored (G := G) (D := D) p a u S P
  let cond := getLocal .remaining .-. .lit 1
  have guard (u : ℕ → ℕ) (hu : Inv u) : TestAllowed B u cond := by
    obtain ⟨hf,S,P,hS⟩ := hu
    have hCard : S.card ≤ D.count := by simpa using Finset.card_le_univ S
    have hLoc := hS.remaining.trans_le (hCard.trans hDbB)
    have hHeap : u 24 = p.heap := hS.arrays.heap
    have hRoom : SpillRoom B u := ⟨hPL.trans_eq hHeap.symm, by rw [hHeap]; omega⟩
    exact ⟨⟨getLocal_bounds hRoom hLoc,hI1.trans hIB⟩,by decide⟩
  have step (k : ℕ) : HeapSpec B removeLeaf
      (fun u => Inv u ∧ cond.eval u ≠ 0 ∧ localVal u .remaining ≤ k)
      (fun u => Inv u ∧ localVal u .remaining < k) (4000*C) := by
    rintro u ⟨⟨hf,S,P,hS⟩,hg,hu⟩
    have hCard : 1 < S.card := by change localVal u .remaining-1 ≠ 0 at hg; rw [hS.remaining] at hg; omega
    obtain ⟨out,t,l,q,ht,he,hLeaf,hOut,hfOut⟩ := exec_removeOneLeaf h hf hS hCard
    refine ⟨out,t,?_,he,⟨hf.chainBelow hML hfOut,_,_,hOut⟩,?_⟩
    · simpa [C,Nat.mul_assoc] using ht
    · rw [hOut.remaining,Finset.card_erase_of_mem hLeaf.1]; have := hS.remaining; omega
  have loop := HeapSpec.loop Inv (fun u => localVal u .remaining) guard step D.count
  obtain ⟨endState,tm,htm,heM,hInv,hG⟩ := loop z ⟨⟨hzInput,Finset.univ,_,initStored⟩,by simp [initStored.remaining]⟩
  obtain ⟨hfM,S,P,hTables⟩ := hInv
  have hCardFinal : S.card ≤ 1 := by change localVal endState .remaining-1 = 0 at hG; rw [hTables.remaining] at hG; omega
  obtain ⟨out,tf,htf,heF,hoBit,ho⟩ := exec_finishDP h hfM hTables hCardFinal
  have run := heS.seq (heZ.seq (heM.seq (HeapExec.finishSequence heF)))
  refine ⟨out,_,?_,run,hoBit,ho⟩
  change ts+(tz+(tm+tf)) ≤ 8000*dpSteps G L D
  rw [layoutPlan_cost, ← Nat.mul_assoc]
  change ts+(tz+(tm+tf)) ≤ 8000*I^8*p.capacity
  change ts ≤ m 23*(29*a+60)+70*p.bags+130 at hts
  rw [← hDb] at hts
  change tz ≤ D.count*(1000*I^2*p.capacity+18)+12 at htz
  change tm ≤ D.count*(6+4000*C+2)+6+1 at htm
  change tf ≤ D.count*(500*I^2*p.capacity+18)+17 at htf
  have haC := Nat.mul_le_mul hI23 (show 29*a+60 ≤ 29*I+60 by omega)
  have hS1 : ts ≤ 300*I^2 := by nlinarith only [hts,haC,hIP,hI2,hID]
  have hS2 : 300*I^2 ≤ 300*C := by
    unfold C
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hPC
  have hZ1 : 1000*I^2*p.capacity+18 ≤ 1018*C := by
    rw [Nat.mul_assoc]
    change 1000*C+18 ≤ _; omega
  have hM1 : 6+4000*C+2 ≤ 4008*C := by omega
  have hF1 : 500*I^2*p.capacity+18 ≤ 518*C := by
    rw [Nat.mul_assoc]
    change 500*C+18 ≤ _; omega
  have hZT : D.count*(1000*I^2*p.capacity+18) ≤ 1018*(I*C) := by
    calc _ ≤ I*(1018*C) := Nat.mul_le_mul hID hZ1
         _ = _ := by ac_rfl
  have hMT : D.count*(6+4000*C+2) ≤ 4008*(I*C) := by
    calc _ ≤ I*(4008*C) := Nat.mul_le_mul hID hM1
         _ = _ := by ac_rfl
  have hFT : D.count*(500*I^2*p.capacity+18) ≤ 518*(I*C) := by
    calc _ ≤ I*(518*C) := Nat.mul_le_mul hID hF1
         _ = _ := by ac_rfl
  have htSum : ts+tz+tm+tf ≤ 6000*(I*C) := by
    have hCI' : C ≤ I*C := Nat.le_mul_of_pos_left _ hI1
    omega
  have hPow : I^3 ≤ I^8 := Nat.pow_le_pow_right hI1 (by decide)
  calc
    _ ≤ 6000*(I*C) := by omega
    _ = 6000*I^3*p.capacity := by unfold C; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 6000 ≤ 8000) hPow)

end FasterExactColoring.ThreeColor

open FasterExactColoring.ThreeColor in
theorem solution :
    ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧ deterministic A ∧
      ∀ (n k : ℕ) (G : GraphInput n) (L : Fin n → Finset (Fin k))
        (D : TreeData n), D.valid G →
        let x := graphCode G ++ listCode L ++ D.code
        runWithin A x (polynomial C d x * widthFactor k D.width)
          (answers (listColorable G L)) := by
  exact FasterExactColoring.ThreeColor.reduction_to_heap ⟨8000,fun _ _ G L D hD m hm => FasterExactColoring.ThreeColor.exec_dpHeap G L D hD m hm⟩
