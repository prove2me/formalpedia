-- Prove2me | solution 1 for CycleRankParityOptimization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:26:17.178971+00:00
-- url     : https://prove2.me/submissions/33154d3a-67e0-4e27-ab95-e1cff55f6353

import Definitions.hex_1f.hex_c9.Def_B66P0619

open ParityForest
open scoped BigOperators

namespace ParityForest

private theorem optPlus {S T : Set ℤ} {x y : Price} (a : optimal S x) (b : optimal T y) :
    optimal (costsSum S T) (plus x y) := by
  cases x with
  | none =>
    change S=∅ at a
    subst S
    simp [optimal,plus,costsSum]
  | some c =>
    cases y with
    | none =>
      change T=∅ at b
      subst T
      simp [optimal,plus,costsSum]
    | some d =>
      change IsLeast S c at a
      change IsLeast T d at b
      change IsLeast (costsSum S T) (c+d)
      refine ⟨⟨c,a.1,d,b.1,rfl⟩,?_⟩
      rintro _ ⟨u,hu,v,hv,rfl⟩
      exact add_le_add (a.2 hu) (b.2 hv)

private theorem optChoose {S T : Set ℤ} {x y : Price} (a : optimal S x) (b : optimal T y) :
    optimal (S∪T) (choose x y) := by
  cases x with
  | none =>
    change S=∅ at a
    subst S
    simpa [choose] using b
  | some c =>
    cases y with
    | none =>
      change T=∅ at b
      subst T
      simpa [choose] using a
    | some d =>
      change IsLeast S c at a
      change IsLeast T d at b
      change IsLeast (S∪T) (min c d)
      refine ⟨?_,fun _ h => h.elim (fun h => (min_le_left ..).trans (a.2 h))
        (fun h => (min_le_right ..).trans (b.2 h))⟩
      rcases le_total c d with h | h
      · rw [min_eq_left h]; exact Or.inl a.1
      · rw [min_eq_right h]; exact Or.inr b.1

private theorem both_bit (f : Bool→Price) (b : Bool) : atBit (both f) b=f b := by cases b <;> rfl

private theorem message_correct {V C : Type} (p : V→Bool→Price) (g : C→Bool)
    {k : Bool} (t : Tree V C k) : ∀ b, optimal (costs p g t b) (atBit (messages p g t) b) := by
  induction t with
  | var v =>
    intro b
    rw [messages,both_bit]
    cases h : p v b with
    | none => simp [h,optimal,costs]
    | some x =>
      refine ⟨by simp [costs,h],?_⟩
      intro y hy
      have eq : x=y := Option.some.inj (h.symm.trans hy)
      exact eq.le
  | con c =>
    intro b
    rw [messages,both_bit]
    by_cases h : b=g c
    · simp only [h,if_true,costs,true_and,optimal]
      exact ⟨rfl,fun _ h' => h'.symm.le⟩
    · simp [h,costs,optimal]
  | attachCon t s it is =>
    intro b
    rw [messages,both_bit]
    exact optPlus (it b) (is b)
  | attachVar t s it is =>
    intro b
    rw [messages,both_bit]
    exact optChoose (optPlus (it b) (is false)) (optPlus (it (!b)) (is true))

private theorem forest_correct {V C : Type} (p : V→Bool→Price) (g : C→Bool)
    (F : Forest V C) : optimal (forestCosts p g F) (valueForest p g F) := by
  have one (t : Tree V C false ⊕ Tree V C true) :
      optimal (costsOf p g t) (valueTree p g t) := by
    cases t with
    | inl t => exact optChoose (message_correct p g t false) (message_correct p g t true)
    | inr t => exact message_correct p g t false
  induction F with
  | nil => exact ⟨rfl,fun _ h => (Set.mem_singleton_iff.mp h).symm.le⟩
  | cons t ts ih => exact optPlus (one t) ih

private theorem nodeUpdates {V C : Type} {k : Bool} (t : Tree V C k) : updates t ≤ 12*nodes t := by
  induction t <;> simp only [updates,nodes,Nat.mul_add] at * <;> omega

private theorem acyclicCount {U : Type} [Fintype U] (F : SimpleGraph U)
    [Fintype F.edgeSet] (af : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent=Fintype.card U := by
  classical
  letI : Fintype F.ConnectedComponent := Fintype.ofFinite _
  letI (c : F.ConnectedComponent) : Fintype c := Subtype.fintype _
  let E : (Σ c : F.ConnectedComponent, c) ≃ U :=
    { toFun := fun z => z.2.1
      invFun := fun u => ⟨F.connectedComponentMk u,⟨u,rfl⟩⟩
      left_inv := by
        rintro ⟨c,⟨v,h⟩⟩
        have h' : F.connectedComponentMk v=c := h
        subst c
        rfl
      right_inv := fun _ => rfl }
  have cardParts : (∑ c : F.ConnectedComponent,Fintype.card c)=Fintype.card U :=
    Fintype.card_sigma.symm.trans (Fintype.card_congr E)
  have D (c : F.ConnectedComponent) (v : c) : c.toSimpleGraph.degree v=F.degree v.1 := by
    change (F.induce (↑c : Set U)).degree v=F.degree v.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
    have I : F.neighborSet v.1 ⊆ (↑c : Set U) := fun _ h => c.mem_supp_of_adj_mem_supp v.2 h
    have h := congrArg Finset.card (F.map_neighborFinset_induce_of_neighborSet_subset I)
    simpa only [Finset.card_map] using h
  have degreeParts :
      (∑ c : F.ConnectedComponent,∑ v : c,c.toSimpleGraph.degree v)=∑ v : U,F.degree v := by
    let f := fun z : (Σ c : F.ConnectedComponent, c) => z.1.toSimpleGraph.degree z.2
    exact (Fintype.sum_sigma f).symm.trans (Fintype.sum_equiv E f _ (fun z => D z.1 z.2))
  simp_rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at degreeParts
  rw [← Finset.mul_sum] at degreeParts
  have edgeParts : (∑ c : F.ConnectedComponent,c.toSimpleGraph.edgeFinset.card)=F.edgeFinset.card :=
    Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ) by decide) (by
      have eq : (@SimpleGraph.edgeFinset U F F.fintypeEdgeSet).card=F.edgeFinset.card := by
        congr 2
        exact Subsingleton.elim _ _
      simpa only [eq] using degreeParts)
  have t (c : F.ConnectedComponent) := (af.isTree_connectedComponent c).card_edgeFinset
  rw [← cardParts,← edgeParts,Nat.card_eq_fintype_card]
  simp only [← t,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ,mul_one]

private theorem componentCount {U : Type} (F G : SimpleGraph U) (h : F.Reachable=G.Reachable) :
    Nat.card F.ConnectedComponent=Nat.card G.ConnectedComponent := by
  have e : F.reachableSetoid=G.reachableSetoid := Setoid.ext fun x y =>
    show F.Reachable x y ↔ G.Reachable x y from by rw [h]
  change Nat.card (Quotient F.reachableSetoid)=Nat.card (Quotient G.reachableSetoid)
  rw [e]

private theorem markedBound {U : Type} [Fintype U] (G : SimpleGraph U) [Fintype G.edgeSet]
    (side : Set U) (cover : coversVariables G side) :
    ∃ (F : SimpleGraph U) (S : Finset U), F≤G ∧ F.IsAcyclic ∧ F.Reachable=G.Reachable ∧
      Nat.card (G.edgeSet \ F.edgeSet : Set (Sym2 U))=excess G ∧
      (↑S : Set U) ⊆ side ∧ S.card≤excess G ∧
      (∀ e ∈ G.edgeSet \ F.edgeSet, ∃ v ∈ S, v∈e) ∧
      (G.induce ((↑S : Set U)ᶜ)).IsAcyclic := by
  classical
  obtain ⟨F,le,acyclic,r⟩ := G.exists_isAcyclic_reachable_eq_le
  let I := G.edgeFinset \ F.edgeFinset
  have nonforest (e : I) : ∃ v∈side,v∈e.1 :=
    cover e.1 (SimpleGraph.mem_edgeFinset.mp ((Finset.mem_sdiff.mp e.2).1))
  let pick := fun e : I => Classical.choose (nonforest e)
  let S := (Finset.univ : Finset I).image pick
  have leb : F.edgeFinset⊆G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono le (SimpleGraph.mem_edgeFinset.mp he))
  have e := acyclicCount F acyclic
  rw [componentCount F G r] at e
  have card : I.card+F.edgeFinset.card=G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card leb
  have hI : I.card=excess G := by unfold excess; omega
  have sdiff : (↑I : Set (Sym2 U))=G.edgeSet \ F.edgeSet := by
    simp [I,Finset.coe_sdiff]
  refine ⟨F,S,le,acyclic,r,?_,?_,?_,?_,?_⟩
  · rw [← sdiff]
    change Nat.card ↥I=excess G
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,hI]
  · intro v hv
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    exact (Classical.choose_spec (nonforest e)).1
  · rw [← hI]
    simpa only [Finset.card_univ,Fintype.card_coe] using
      (Finset.card_image_le (s:=Finset.univ) (f:=pick))
  · intro d hd
    have hd' : d∈I := by
      change d∈(↑I : Set (Sym2 U))
      rw [sdiff]
      exact hd
    let dd : I := ⟨d,hd'⟩
    exact ⟨pick dd,Finset.mem_image_of_mem _ (Finset.mem_univ _),(Classical.choose_spec (nonforest dd)).2⟩
  · apply SimpleGraph.IsAcyclic.anti _ (acyclic.induce ((↑S : Set U)ᶜ))
    intro x y hxy
    have hG : s(x.1,y.1) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    by_contra hn
    have hF : s(x.1,y.1) ∉ F.edgeFinset := fun H => hn (SimpleGraph.mem_edgeFinset.mp H)
    let e : I := ⟨s(x.1,y.1),Finset.mem_sdiff.mpr ⟨hG,hF⟩⟩
    have inS : pick e∈S := Finset.mem_image_of_mem pick (Finset.mem_univ e)
    have inEdge := (Classical.choose_spec (nonforest e)).2
    change pick e∈s(x.1,y.1) at inEdge
    rcases Sym2.mem_iff.mp inEdge with hx | hy
    · exact x.2 (hx ▸ inS)
    · exact y.2 (hy ▸ inS)

section Valuations

variable {V C : Type} [DecidableEq V]

private theorem root_mem : ∀ t : Tree V C false, rootVar t ∈ treeVars t
  | .var v => by simp [rootVar,treeVars]
  | .attachCon t s => by
    simpa only [rootVar,treeVars] using Finset.mem_union_left (treeVars s) (root_mem t)

private theorem root_sat (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) :
    ∀ (t : Tree V C false) (b : Bool), treeSat p g x t b → x (rootVar t)=b
  | .var v,_,h => by simpa only [rootVar] using h.1
  | .attachCon t _,b,h => by simpa only [rootVar] using root_sat p g x t b h.1

private theorem glue (L R : Finset V) (apart : Disjoint L R) (x y : V→Bool) :
    ∃ z : V→Bool, (∀ v∈L,z v=x v) ∧ ∀ v∈R,z v=y v := by
  refine ⟨fun v => if v∈L then x v else y v,fun v hv=> if_pos hv,fun v hv=> ?_⟩
  exact if_neg (fun h => Finset.disjoint_left.mp apart h hv)

private theorem tree_stable (p : V→Bool→Price) (g : C→Bool) (x y : V→Bool)
    {k : Bool} (t : Tree V C k) :
    (∀ v∈treeVars t,x v=y v) →
      (∀ b,treeSat p g x t b ↔ treeSat p g y t b) ∧ bitCost p x t=bitCost p y t := by
  induction t with
  | var v =>
    intro e
    have hv := e v (Finset.mem_singleton_self v)
    simp [treeSat,bitCost,hv]
  | con c => simp [treeSat,bitCost]
  | attachCon t s it is =>
    intro e
    have L := it (fun v hv => e v (Finset.mem_union_left (treeVars s) hv))
    have R := is (fun v hv => e v (Finset.mem_union_right (treeVars t) hv))
    simp [treeSat,bitCost,L.1,R.1,L.2,R.2]
  | attachVar t s it is =>
    intro e
    have L := it (fun v hv => e v (Finset.mem_union_left (treeVars s) hv))
    have R := is (fun v hv => e v (Finset.mem_union_right (treeVars t) hv))
    have z := e (rootVar s) (Finset.mem_union_right (treeVars t) (root_mem s))
    simp [treeSat,bitCost,z,L.1,R.1,L.2,R.2]

private theorem merge_costs (p : V→Bool→Price) (g : C→Bool) {k l : Bool}
    (t : Tree V C k) (s : Tree V C l) (d : Disjoint (treeVars t) (treeVars s)) (b e : Bool) (n : ℤ)
    (T : ∀ b n, n∈costs p g t b ↔ ∃ x,treeSat p g x t b ∧ bitCost p x t=n)
    (S : ∀ b n, n∈costs p g s b ↔ ∃ x,treeSat p g x s b ∧ bitCost p x s=n) :
    n∈costsSum (costs p g t b) (costs p g s e) ↔
      ∃ x, (treeSat p g x t b ∧ treeSat p g x s e) ∧ bitCost p x t+bitCost p x s=n := by
  constructor
  · rintro ⟨a,ha,c,hc,rfl⟩
    obtain ⟨x,hx,ax⟩ := (T b a).mp ha
    obtain ⟨y,hy,ay⟩ := (S e c).mp hc
    obtain ⟨z,zL,zR⟩ := glue _ _ d x y
    have A := tree_stable p g z x t zL
    have B := tree_stable p g z y s zR
    exact ⟨z,⟨(A.1 b).mpr hx,(B.1 e).mpr hy⟩,by rw [A.2,B.2,ax,ay]⟩
  · rintro ⟨x,⟨ht,hs⟩,e⟩
    exact ⟨_,(T b _).mpr ⟨x,ht,rfl⟩,_,(S _ _).mpr ⟨x,hs,rfl⟩,e.symm⟩

private theorem tree_rep (p : V→Bool→Price) (g : C→Bool) {k : Bool} (t : Tree V C k) :
    treeSeparate t → ∀ b n,n∈costs p g t b ↔ ∃ x,treeSat p g x t b ∧ bitCost p x t=n := by
  induction t with
  | var v =>
    intro _ b n
    change p v b=some n ↔ ∃ x : V→Bool, (x v=b ∧ ∃ z,p v b=some z) ∧ (p v (x v)).getD 0=n
    constructor
    · intro h
      exact ⟨fun _ => b,⟨rfl,n,h⟩,by simp [h]⟩
    · rintro ⟨x,⟨eq,z,h⟩,e⟩
      simp only [eq,h,Option.getD_some] at e
      simpa only [e] using h
  | con c =>
    intro _ b n
    change b=g c ∧ n=0 ↔ ∃ (_ : V→Bool), b=g c ∧ 0=n
    exact ⟨fun h=>⟨fun _=>false,h.1,h.2.symm⟩,fun ⟨_,h⟩=>⟨h.1,h.2.symm⟩⟩
  | attachCon t s it is =>
    rintro ⟨ht,hs,d⟩ b n
    exact merge_costs p g t s d b b n (it ht) (is hs)
  | attachVar t s it is =>
    rintro ⟨ht,hs,d⟩ b n
    let U₀ := merge_costs p g t s d b false n (it ht) (is hs)
    let U₁ := merge_costs p g t s d (!b) true n (it ht) (is hs)
    change (_ ∨ _) ↔ ∃ x, (treeSat p g x t (Bool.xor b (x (rootVar s))) ∧
      treeSat p g x s (x (rootVar s))) ∧ bitCost p x t+bitCost p x s=n
    constructor
    · rintro (h | h)
      · obtain ⟨x,⟨a,c⟩,e⟩ := U₀.mp h
        exact ⟨x,by simpa only [root_sat p g x s false c,Bool.xor_false] using And.intro (And.intro a c) e⟩
      · obtain ⟨x,⟨a,c⟩,e⟩ := U₁.mp h
        exact ⟨x,by simpa only [root_sat p g x s true c,Bool.xor_true] using And.intro (And.intro a c) e⟩
    · rintro ⟨x,⟨a,c⟩,e⟩
      cases h : x (rootVar s)
      · exact Or.inl (U₀.mpr ⟨x,by simpa only [h,Bool.xor_false] using And.intro (And.intro a c) e⟩)
      · exact Or.inr (U₁.mpr ⟨x,by simpa only [h,Bool.xor_true] using And.intro (And.intro a c) e⟩)

private theorem comp_stable (p : V→Bool→Price) (g : C→Bool) (x y : V→Bool)
    (t : Tree V C false ⊕ Tree V C true) (h : ∀ v∈owned t,x v=y v) :
    (componentSat p g x t↔componentSat p g y t) ∧ componentCost p x t=componentCost p y t := by
  cases t with
  | inl t =>
    have A := tree_stable p g x y t h
    have B := h (rootVar t) (root_mem t)
    change (treeSat p g x t (x (rootVar t)) ↔ treeSat p g y t (y (rootVar t))) ∧ _
    exact ⟨(A.1 _).trans (by rw [B]),A.2⟩
  | inr t =>
    have A := tree_stable p g x y t h
    exact ⟨A.1 false,A.2⟩

private theorem forest_stable (p : V→Bool→Price) (g : C→Bool) (x y : V→Bool)
    (F : Forest V C) : (∀ v∈forestVars F,x v=y v) →
      (forestSat p g x F↔forestSat p g y F) ∧ assignmentCost p x F=assignmentCost p y F := by
  induction F with
  | nil => simp [forestSat,assignmentCost]
  | cons t F ih =>
    intro h
    have L := comp_stable p g x y t (fun v hv => h v (Finset.mem_union_left (forestVars F) hv))
    have R := ih (fun v hv => h v (Finset.mem_union_right (owned t) hv))
    exact ⟨and_congr L.1 R.1,by simp [assignmentCost,L.2,R.2]⟩

private def separateComp (t : Tree V C false ⊕ Tree V C true) : Prop :=
  match t with | .inl t => treeSeparate t | .inr t => treeSeparate t

private theorem component_rep (p : V→Bool→Price) (g : C→Bool)
    (t : Tree V C false ⊕ Tree V C true) (W : separateComp t) (n : ℤ) :
    n∈costsOf p g t ↔ ∃ x, componentSat p g x t ∧ componentCost p x t=n := by
  cases t with
  | inl t =>
    have T := tree_rep p g t W
    change (_ ∨ _) ↔ ∃ x,treeSat p g x t (x (rootVar t)) ∧ bitCost p x t=n
    constructor
    · rintro (h | h)
      · obtain ⟨x,hx,ex⟩ := (T false n).mp h
        exact ⟨x,by rwa [root_sat p g x t false hx],ex⟩
      · obtain ⟨x,hx,ex⟩ := (T true n).mp h
        exact ⟨x,by rwa [root_sat p g x t true hx],ex⟩
    · rintro ⟨x,hx,ex⟩
      cases e : x (rootVar t)
      · exact Or.inl ((T false n).mpr ⟨x,by simpa only [e] using hx,ex⟩)
      · exact Or.inr ((T true n).mpr ⟨x,by simpa only [e] using hx,ex⟩)
  | inr t => exact tree_rep p g t W false n

private theorem forest_rep (p : V→Bool→Price) (g : C→Bool) (F : Forest V C) :
    separated F → ∀ n,n∈forestCosts p g F ↔ ∃ x,forestSat p g x F ∧ assignmentCost p x F=n := by
  induction F with
  | nil =>
    intro _ n
    exact ⟨fun h => ⟨fun _ => false,trivial,(Set.mem_singleton_iff.mp h).symm⟩,
      fun ⟨_,_,h⟩ => Set.mem_singleton_iff.mpr h.symm⟩
  | cons t F ih =>
    intro W n
    have H : separateComp t ∧ separated F ∧ Disjoint (owned t) (forestVars F) := by
      cases t <;> exact W
    have T := component_rep p g t H.1
    have R := ih H.2.1
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨x,hx,ex⟩ := (T a).mp ha
      obtain ⟨y,hy,ey⟩ := (R b).mp hb
      obtain ⟨z,zL,zR⟩ := glue _ _ H.2.2 x y
      have L := comp_stable p g z x t zL
      have H := forest_stable p g z y F zR
      exact ⟨z,⟨L.1.mpr hx,H.1.mpr hy⟩,by simp [assignmentCost,L.2,H.2,ex,ey]⟩
    · rintro ⟨x,⟨ha,hb⟩,e⟩
      exact ⟨_,(T _).mpr ⟨x,ha,rfl⟩,_,(R _).mpr ⟨x,hb,rfl⟩,e.symm⟩

private def agrees (A S B : Finset V) (x : V→Bool) : Prop :=
  ∀ v∈A, v∈S → x v=decide (v∈B)

private theorem agreed_union (L R S B : Finset V) (x : V→Bool) :
    agrees (L∪R) S B x ↔ agrees L S B x ∧ agrees R S B x := by
  constructor
  · intro h
    exact ⟨fun v hv => h v (Finset.mem_union_left _ hv),fun v hv => h v (Finset.mem_union_right _ hv)⟩
  · rintro ⟨l,r⟩ v h
    exact (Finset.mem_union.mp h).elim (l v) (r v)

private theorem tree_pin (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) (S B : Finset V)
    {k : Bool} (t : Tree V C k) :
    (∀ b, treeSat (restrictPrice p S B) g x t b ↔ treeSat p g x t b ∧ agrees (treeVars t) S B x) ∧
      (agrees (treeVars t) S B x → bitCost (restrictPrice p S B) x t=bitCost p x t) := by
  induction t with
  | var v =>
    have H : agrees (treeVars (.var (C:=C) v)) S B x ↔ (v∈S→x v=decide (v∈B)) := by
      simp [agrees,treeVars]
    constructor
    · intro b
      rw [H]
      by_cases e : x v=b
      · subst b
        by_cases d : v∈S ∧ x v≠decide (v∈B)
        · simp [treeSat,restrictPrice,d]
        · have yes : v∈S→x v=decide (v∈B) := fun hv => by
            by_contra n
            exact d ⟨hv,n⟩
          constructor
          · intro h
            refine ⟨?_,yes⟩
            simpa [treeSat,restrictPrice,d] using h
          · intro h
            simpa [treeSat,restrictPrice,d] using h.1
      · simp [treeSat,e]
    · intro h
      change (restrictPrice p S B v (x v)).getD 0=(p v (x v)).getD 0
      have ne : ¬ (v∈S ∧ x v≠decide (v∈B)) := fun n => n.2 (H.mp h n.1)
      simp [restrictPrice,ne]
  | con c => simp [treeSat,treeVars,agrees,bitCost]
  | attachCon t s it is =>
    constructor
    · intro b
      simp only [treeSat,treeVars,agreed_union,it.1,is.1]
      tauto
    · intro h
      obtain ⟨l,r⟩ := (agreed_union _ _ _ _ _).mp h
      simp [bitCost,it.2 l,is.2 r]
  | attachVar t s it is =>
    constructor
    · intro b
      simp only [treeSat,treeVars,agreed_union,it.1,is.1]
      tauto
    · intro h
      obtain ⟨l,r⟩ := (agreed_union _ _ _ _ _).mp h
      simp [bitCost,it.2 l,is.2 r]

private theorem forest_pin (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) (S B : Finset V)
    (F : Forest V C) :
    (forestSat (restrictPrice p S B) g x F ↔ forestSat p g x F ∧ agrees (forestVars F) S B x) ∧
    (agrees (forestVars F) S B x → assignmentCost (restrictPrice p S B) x F=assignmentCost p x F) := by
  induction F with
  | nil => simp [forestSat,agrees,forestVars,assignmentCost]
  | cons t F ih =>
    have H : (componentSat (restrictPrice p S B) g x t ↔ componentSat p g x t ∧ agrees (owned t) S B x) ∧
      (agrees (owned t) S B x → componentCost (restrictPrice p S B) x t=componentCost p x t) := by
      rcases t with t | t
      · have h := tree_pin p g x S B t
        exact ⟨h.1 _,h.2⟩
      · have h := tree_pin p g x S B t
        exact ⟨h.1 _,h.2⟩
    constructor
    · simp only [forestSat,forestVars,agreed_union,H.1,ih.1]
      tauto
    · intro h
      obtain ⟨l,r⟩ := (agreed_union _ _ _ _ _).mp h
      simp [assignmentCost,H.2 l,ih.2 r]

private theorem target_fixed [DecidableEq C] (g : C→Bool) (E : Finset (V×C)) (S B : Finset V)
    (cover : ∀ e∈E,e.1∈S) (x : V→Bool) (same : ∀ v∈S,x v=decide (v∈B)) :
    flipTarget g E x=flipTarget g E (fun v => decide (v∈B)) := by
  funext c
  have z : (∑ e∈E,if e.2=c ∧ x e.1=true then (1:ℕ) else 0)=
      ∑ e∈E,if e.2=c ∧ decide (e.1∈B)=true then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro e he
    rw [same _ (cover e he)]
  unfold flipTarget
  simp only [z]

private theorem branch_cover [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool)
    (E : Finset (V×C)) (S : Finset V) (W : separated F)
    (support : S⊆forestVars F) (cover : ∀ e∈E,e.1∈S) :
    {n : ℤ | ∃ B∈S.powerset, n∈branchCost F p g E S B}=allowedCosts F p g E := by
  ext n
  constructor
  · rintro ⟨B,hB,hn⟩
    let g' := flipTarget g E (fun v => decide (v∈B))
    obtain ⟨x,hx,ex⟩ := (forest_rep (restrictPrice p S B) g' F W n).mp hn
    obtain ⟨ok,agree⟩ := (forest_pin p g' x S B F).1.mp hx
    have G := target_fixed g E S B cover x (fun v hv => agree v (support hv) hv)
    refine ⟨x,?_,((forest_pin p g' x S B F).2 agree).symm.trans ex⟩
    exact G.symm ▸ ok
  · rintro ⟨x,ok,ex⟩
    let B := S.filter (fun v => x v=true)
    have hB : B∈S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have agree (v : V) (h : v∈S) : x v=decide (v∈B) := by
      apply Bool.eq_iff_iff.mpr
      simp [B,h]
    have G := target_fixed g E S B cover x agree
    let g' := flipTarget g E (fun v => decide (v∈B))
    have C : agrees (forestVars F) S B x := fun v _ h => agree v h
    have H := forest_pin p g' x S B F
    have ok' : forestSat p g' x F := by unfold g'; rw [← G]; exact ok
    refine ⟨B,hB,(forest_rep (restrictPrice p S B) g' F W n).mpr
      ⟨x,H.1.mpr ⟨ok',C⟩,(H.2 C).trans ex⟩⟩

private theorem solve_correct [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool)
    (E : Finset (V×C)) (S : Finset V) (W : separated F)
    (support : S⊆forestVars F) (cover : ∀ e∈E,e.1∈S) :
    optimal (allowedCosts F p g E) (solve F p g E S) := by
  let cost (B : Finset V) := branchCost F p g E S B
  let val (B : Finset V) := valueForest (restrictPrice p S B) (flipTarget g E fun v => decide (v∈B)) F
  have loop (all : List (Finset V)) :
      optimal {n : ℤ | ∃ B∈all,n∈cost B} (all.foldr (fun B r => choose (val B) r) none) := by
    induction all with
    | nil => simp [optimal]
    | cons B all ih =>
      have union : {n : ℤ | ∃ B' ∈ B::all,n∈cost B'}=cost B∪{n : ℤ | ∃ B'∈all,n∈cost B'} := by
        ext n
        simp [List.mem_cons,exists_or,or_and_right]
      rw [union,List.foldr_cons]
      exact optChoose (forest_correct _ _ F) ih
  have h := loop S.powerset.toList
  simp only [Finset.mem_toList] at h
  rw [branch_cover F p g E S W support cover] at h
  exact h

private theorem work_bound [DecidableEq C] (F : Forest V C) (E : Finset (V×C)) (S : Finset V)
    (r : ℕ) (upper : E.card≤r) (hS : S.card≤E.card) :
    enumerationWork F E S≤2^r*(1+14*incidenceSize F E) := by
  have pos {k : Bool} (t : Tree V C k) : 1≤nodes t := by cases t <;> simp [nodes]
  have w (t : Tree V C false ⊕ Tree V C true) : componentWork t≤14*componentSize t := by
    rcases t with t | t
    · have h := nodeUpdates t
      have H := pos t
      change updates t+2≤14*nodes t
      omega
    · have h := nodeUpdates t
      have H := pos t
      change updates t+2≤14*nodes t
      omega
  have d : (F.map componentWork).sum≤14*(F.map componentSize).sum := by
    induction F with
    | nil => simp
    | cons t F ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (w t) ih
  unfold enumerationWork incidenceSize
  rw [Finset.card_powerset]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hS.trans upper))
  omega

private theorem exact_algorithm [DecidableEq C]
    (F : Forest V C) (p : V→Bool→Price) (g : C→Bool) (E : Finset (V×C))
    (hF : separated F) (hE : ∀ e∈E,e.1∈forestVars F) :
    optimal (allowedCosts F p g E) (solve F p g E (E.image Prod.fst)) ∧
    enumerationWork F E (E.image Prod.fst)≤2^E.card*(1+14*incidenceSize F E) := by
  refine ⟨solve_correct F p g E _ hF ?_ ?_,work_bound F E _ E.card (le_refl _) Finset.card_image_le⟩
  · intro v h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact hE e he
  · intro e he
    exact Finset.mem_image_of_mem _ he

end Valuations

end ParityForest

open ParityForest

theorem solution :
    (∀ {U : Type} [Fintype U] (G : SimpleGraph U) [Fintype G.edgeSet]
        (side : Set U), coversVariables G side →
      ∃ (F : SimpleGraph U) (S : Finset U), F≤G ∧ F.IsAcyclic ∧ F.Reachable=G.Reachable ∧
        Nat.card (G.edgeSet \ F.edgeSet : Set (Sym2 U))=excess G ∧
        (↑S : Set U)⊆side ∧ S.card≤excess G ∧
        (∀ e ∈ G.edgeSet \ F.edgeSet, ∃ v ∈ S, v∈e) ∧
        (G.induce ((↑S : Set U)ᶜ)).IsAcyclic) ∧
    (∀ {V C : Type} [DecidableEq V] [DecidableEq C] (F : Forest V C)
        (p : V→Bool→Price) (g : C→Bool) (E : Finset (V×C)),
      separated F → (∀ e∈E,e.1∈forestVars F) →
        optimal (allowedCosts F p g E) (solve F p g E (E.image Prod.fst)) ∧
        enumerationWork F E (E.image Prod.fst)≤2^E.card*(1+14*incidenceSize F E)) := by
  exact ⟨fun G _ side h => markedBound G side h,fun F p g E hf he => exact_algorithm F p g E hf he⟩
