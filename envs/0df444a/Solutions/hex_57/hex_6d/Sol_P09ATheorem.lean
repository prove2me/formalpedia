-- Prove2me | solution 1 for P09ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:52:11.281072+00:00
-- url     : https://prove2.me/submissions/4fb1668a-ac4a-45c1-87b0-a7b6840a9905

module
public import Definitions.hex_50.hex_0e.Def_P09AResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 650000
namespace ProjectedWidth
open Finset Classical
noncomputable section
variable {V W C T : Type} [Fintype V] {w D K : ℕ} {E : Encoding V W C}

namespace Tree
variable (B : Tree T) (p : V → T) [Fintype T] [Nonempty T]
private def part (r b : T) := univ.filter (fun v => B.dir r (p v)=b)
private def branch (r b : T) := univ.filter (fun t => B.dir r t=b)
private theorem center_exists : ∃ r, ∀ b, b≠r → 2*(B.part p r b).card≤Fintype.card V := by
  by_contra! no
  let H : Finset (T × T) := univ.filter (fun a => a.2≠a.1 ∧ Fintype.card V < 2*(B.part p a.1 a.2).card)
  obtain ⟨r⟩ := ‹Nonempty T›
  obtain ⟨b,br,hb⟩ := no r
  obtain ⟨⟨u,v⟩,h,m⟩ := exists_min_image H (fun a => (B.branch a.1 a.2).card)
    ⟨(r,b),mem_filter.mpr ⟨mem_univ _,br,hb⟩⟩
  obtain ⟨ne,high⟩ : v≠u ∧ Fintype.card V < 2*(B.part p u v).card := (mem_filter.mp h).2
  obtain ⟨z,vz,hz⟩ := no v
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(B.part p u v).card by omega)
  have step : B.dir u (p i)=v := (mem_filter.mp hi).2
  have e := B.edge u (p i) (fun eq => ne (step.symm.trans ((B.center _ _).mpr eq)))
  rw [step] at e
  have rev : z≠u := by
    intro hzu;subst z
    have dis : Disjoint (B.part p u v) (B.part p v u) := by
      apply disjoint_left.mpr;intro i a b;exact (e _).mp (mem_filter.mp a).2 (mem_filter.mp b).2
    have bound := card_le_univ (B.part p u v ∪ B.part p v u)
    rw [card_union_of_disjoint dis] at bound;omega
  have shrink : B.branch v z ⊂ B.branch u v := by
    constructor
    · intro l hl;exact mem_filter.mpr ⟨mem_univ _,(e _).mpr (fun he => rev ((mem_filter.mp hl).2.symm.trans he))⟩
    · intro back;have ev := (B.center v v).mpr rfl
      have hv : v∈B.branch u v := mem_filter.mpr ⟨mem_univ _,(e _).mpr (fun q => ne (ev.symm.trans q))⟩
      exact vz ((mem_filter.mp (back hv)).2.symm.trans ev)
  exact not_lt_of_ge (m (v,z) (mem_filter.mpr ⟨mem_univ _,vz,hz⟩)) (card_lt_card shrink)
private def pool (r : T) (S : Finset T) := univ.filter (fun i => B.dir r (p i)∈S)
private theorem balanced (r : T) (small : 2*(B.part p r r).card<Fintype.card V)
    (cent : ∀ b, b≠r → 2*(B.part p r b).card≤Fintype.card V) :
    ∃ S, Fintype.card V ≤ 4*min (B.pool p r S).card (Fintype.card V-(B.pool p r S).card) := by
  let N := Fintype.card V
  let L := univ.erase r
  let ok : Finset (Finset T) := univ.filter (fun S => S ⊆ L ∧ N ≤ 4*(B.pool p r S).card)
  have cover : (B.pool p r L).card+(B.part p r r).card=N := by
    have e : B.pool p r L=univ.filter (fun i => B.dir r (p i)≠r) := by ext;simp [pool,L]
    rw [e,Nat.add_comm];exact (card_filter_add_card_filter_not (s:=univ) (fun i => B.dir r (p i)=r)).trans card_univ
  obtain ⟨S,hS,least⟩ := exists_min_image ok card ⟨L,mem_filter.mpr ⟨mem_univ _,Subset.rfl,by unfold N at *;omega⟩⟩
  obtain ⟨sub,lo⟩ : S ⊆ L ∧ N ≤ 4*(B.pool p r S).card := (mem_filter.mp hS).2
  have ne : S.Nonempty := by
    by_contra e;rw [not_nonempty_iff_eq_empty.mp e,show B.pool p r ∅=∅ by simp [pool],card_empty] at lo
    unfold N at lo;omega
  obtain ⟨b,hb⟩ := ne
  have less : 4*(B.pool p r (S.erase b)).card < N := by
    by_contra! h
    exact not_le_of_gt (card_erase_lt_of_mem hb)
      (least _ (mem_filter.mpr ⟨mem_univ _,(erase_subset b S).trans sub,h⟩))
  have e : B.pool p r S ⊆ B.pool p r (S.erase b) ∪ B.part p r b := by
    intro i hi;obtain ⟨u,v⟩ := mem_filter.mp hi
    by_cases ib : B.dir r (p i)=b
    · exact mem_union_right _ (mem_filter.mpr ⟨u,ib⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨u,mem_erase.mpr ⟨ib,v⟩⟩)
  have up := (card_le_card e).trans (card_union_le _ _)
  have s := cent b (mem_erase.mp (sub hb)).1
  refine ⟨S,?_⟩;unfold N at *;omega
end Tree

namespace Graph
variable (G : Graph V D K)
private def near (u : V) := insert u (G.N u)
private theorem reflex (u) : u∈G.near u := mem_insert_self _ _
private theorem flip {u v} (h : u∈G.near v) : v∈G.near u := by
  rcases mem_insert.mp h with h|h
  · subst u;exact G.reflex v
  · exact mem_insert_of_mem (G.sym h)
private def endpts (f : V → V) (i : V) := ({i,f i} : Finset V)
private def conflict (f : V → V) (i j : V) := ∃ x∈endpts f i, ∃ y∈endpts f j, y∈G.near x
private theorem swap {f i j} (a : G.conflict f i j) : G.conflict f j i := by
  obtain ⟨x,hx,y,hy,e⟩ := a;exact ⟨y,hy,x,hx,G.flip e⟩
private theorem cover_union {A B : Type} (s : Finset A) (t : A → Finset B) {d : ℕ}
    (b : ∀ i ∈ s, (t i).card≤d) : (s.biUnion t).card≤s.card*d :=
  card_biUnion_le.trans ((sum_le_sum b).trans (by simp))
private theorem packing (U : Finset V) (f : V → V) (edge : ∀ i∈U, f i∈G.N i) :
    ∃ M : Finset V, M ⊆ U ∧ (∀ i∈M, ∀ j∈M, G.conflict f i j → i=j) ∧
      U.card ≤ M.card * (2*(D+1)^2) := by
  let good (S : Finset V) := ∀ i∈S, ∀ j∈S, G.conflict f i j → i=j
  let choices := U.powerset.filter good
  obtain ⟨M,hM,best⟩ := exists_max_image choices card ⟨∅,mem_filter.mpr ⟨by simp,by simp [good]⟩⟩
  have sub : M ⊆ U := mem_powerset.mp (mem_filter.mp hM).1
  have sep : good M := (mem_filter.mp hM).2
  have max (i) (hi : i∈U) : ∃ j ∈ M, G.conflict f j i := by
    by_contra! none
    have out : i∉M := fun m => none i m ⟨i,mem_insert_self _ _,i,mem_insert_self _ _,G.reflex _⟩
    have ok : good (insert i M) := by
      intro j hj l hl e
      rcases mem_insert.mp hj with rfl|jM <;> rcases mem_insert.mp hl with rfl|lM
      · rfl
      · exact (none _ lM (G.swap e)).elim
      · exact (none _ jM e).elim
      · exact sep _ jM _ lM e
    have z := best (insert i M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),ok⟩)
    rw [card_insert_of_notMem out] at z;omega
  let zone := fun i => ((endpts f i).biUnion G.near).biUnion G.near
  have reach : U ⊆ M.biUnion zone := by
    intro i hi;obtain ⟨j,hj,x,hx,y,hy,e⟩ := max i hi
    refine mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,e⟩,?_⟩⟩
    rcases mem_insert.mp hy with h|h
    · subst y;exact G.reflex _
    · rw [mem_singleton.mp h];exact mem_insert_of_mem (G.sym (edge _ hi))
  have nearCost (x) : (G.near x).card ≤ D+1 := (card_insert_le _ _).trans (Nat.succ_le_succ (G.degree x))
  refine ⟨M,sub,sep,(card_le_card reach).trans (cover_union M zone ?_)⟩
  intro j _
  calc
    _ ≤ ((endpts f j).biUnion G.near).card*(D+1) := cover_union _ _ (fun x _ => nearCost x)
    _ ≤ ((endpts f j).card*(D+1))*(D+1) := Nat.mul_le_mul_right _ (cover_union _ _ (fun x _ => nearCost x))
    _ ≤ (2*(D+1))*(D+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le_two)
    _ = _ := by ring
end Graph

namespace Decomposition
variable (B : Decomposition E T w) (r : T) (S : Finset T)
private def left (i : W) := B.tree.dir r (B.home i) ∈ S
private def stitch (y z : W → Bool) (i : W) := if B.left r S i then y i else z i
private def tag (y : W → Bool) : (↥(B.vars r) → Bool) × (↥(B.clauses r) → Bool) :=
  (fun i => y i,fun c => decide (∃ i, B.left r S i ∧ E.lit c i (y i)))
private theorem combine (y z) (sy : sat E y) (sz : sat E z) (eq : B.tag r S y=B.tag r S z) :
    sat E (B.stitch r S y z) := by
  intro c
  have bag (i) (hi : i∈B.vars r) : y i=z i := congrFun (congrArg Prod.fst eq) ⟨i,hi⟩
  by_contra! missing
  obtain ⟨i,hi⟩ := sy c
  obtain ⟨j,hj⟩ := sz c
  have l : ¬B.left r S i := fun h => missing i (by rw [stitch,if_pos h];exact hi)
  have f : B.left r S j := by by_contra h;exact missing j (by rw [stitch,if_neg h];exact hj)
  have oi : i∉B.vars r := fun h => missing i (by rw [stitch,if_neg l,←bag i h];exact hi)
  have oj : j∉B.vars r := fun h => missing j (by rw [stitch,if_pos f,bag j h];exact hj)
  have diff (u v) (a : i∈B.vars u) (b : j∈B.vars v) : B.tree.dir r u≠B.tree.dir r v := by
    have ei : B.tree.dir r (B.home i)=B.tree.dir r u := by
      by_contra h;exact oi (B.connected _ _ _ _ (B.placed _) a h)
    have ej : B.tree.dir r (B.home j)=B.tree.dir r v := by
      by_contra h;exact oj (B.connected _ _ _ _ (B.placed _) b h)
    intro e;apply l;unfold left at *;rw [ei,e,←ej];exact f
  rcases B.edges with primal|inc
  · obtain ⟨t,a,b⟩ := primal c _ _ _ _ hi hj;exact diff _ _ a b rfl
  · obtain ⟨u,a,m⟩ := inc c _ _ hi;obtain ⟨v,b,n⟩ := inc c _ _ hj
    have cc := B.connectedC _ _ _ _ m n (diff _ _ a b)
    have e : decide (∃ i, B.left r S i ∧ E.lit c i (y i))=decide (∃ i, B.left r S i ∧ E.lit c i (z i)) :=
      congrFun (congrArg Prod.snd eq) ⟨c,cc⟩
    have t : ∃ i, B.left r S i ∧ E.lit c i (y i) := of_decide_eq_true (e.trans (decide_eq_true ⟨j,f,hj⟩))
    obtain ⟨i,u,p⟩ := t;exact missing i (by rw [stitch,if_pos u];exact p)

private theorem inject (G : Graph V D K) (rep : exactProjection G E) (M : Finset V) (f : V → V)
    (split : ∀ i∈M, B.left r S (E.input i) ∧ ¬B.left r S (E.input (f i)) ∧ f i∈G.N i)
    (sep : ∀ i∈M, ∀ j∈M, G.conflict f i j → i=j) : M.card ≤ w+1 := by
  let bad (p : ↥M → Bool) (i : ↥M) := if p i then i.val else f i.val
  let x (p : ↥M → Bool) (j : V) := decide (¬∃ i, bad p i = j)
  have ep (p) (i) : bad p i ∈ Graph.endpts f i.val := by unfold bad Graph.endpts;split <;> simp
  have independent (p) : covers G (x p) := by
    intro u v h;by_contra! no
    have miss (j) (nj : x p j≠true) : ∃ i, bad p i = j := by by_contra e;exact nj (decide_eq_true e)
    obtain ⟨i,rfl⟩ := miss _ no.1;obtain ⟨j,rfl⟩ := miss _ no.2
    have e : i=j := Subtype.ext (sep i i.property j j.property
      ⟨_,ep p i,_,ep p j,mem_insert_of_mem h⟩)
    subst j;exact G.loop _ h
  choose y saty proj using fun p => (rep _).mp (independent p)
  have inside (p q : ↥M → Bool) (eq : B.tag r S (y p)=B.tag r S (y q)) (i : ↥M)
      (e : p i=true) : q i=true := by
    by_contra ne
    obtain ⟨l,g,h⟩ := split i i.property
    let z := B.stitch r S (y p) (y q)
    have a : covers G (fun j => z (E.input j)) := (rep _).mpr ⟨z,B.combine r S _ _ (saty p) (saty q) eq,fun _ => rfl⟩
    have step := a _ _ h
    change z (E.input i)=true ∨ z (E.input (f i))=true at step
    unfold z stitch at step;rw [if_pos l,if_neg g,proj,proj] at step
    rcases step with d|d
    · exact (of_decide_eq_true d) ⟨i,if_pos e⟩
    · exact (of_decide_eq_true d) ⟨i,if_neg ne⟩
  have mono : Function.Injective (fun p => B.tag r S (y p)) := by
    intro p q eq;funext i;exact Bool.eq_iff_iff.mpr ⟨inside p q eq i,inside q p eq.symm i⟩
  have card := Fintype.card_le_of_injective _ mono
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at card
  rw [←pow_add] at card;exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp card).trans (B.width r)
end Decomposition
private theorem lower : Lower := by
  intro V W C T _ _ _ D K w G E rep B
  let p := fun i => B.home (E.input i)
  obtain ⟨r,cent⟩ := B.tree.center_exists p
  by_cases large : Fintype.card V ≤ 2*(B.tree.part p r r).card
  · have small : (B.tree.part p r r).card≤(B.vars r).card := by
      apply card_le_card_of_injOn E.input _ E.input.injective.injOn
      intro i hi;have e := (B.tree.center _ _).mp (mem_filter.mp hi).2
      change E.input i ∈ B.vars r;rw [←e];exact B.placed _
    have m := B.width r
    rw [add_mul];omega
  obtain ⟨S,bal⟩ := B.tree.balanced p r (lt_of_not_ge large) cent
  let A := B.tree.pool p r S
  let U := A.filter (fun i => ∃ j∈G.N i, j∉A)
  have data (i) (hi : i∈U) : ∃ j, j∈G.N i ∧ j∉A := (mem_filter.mp hi).2
  let f := fun i => if h : i∈U then (data i h).choose else i
  have valid (i) (hi : i∈U) : f i∈ G.N i ∧ f i∉A := by
    rw [show f i=(data i hi).choose from dif_pos hi];exact (data i hi).choose_spec
  obtain ⟨M,sub,sep,pack⟩ := G.packing U f (fun i hi => (valid i hi).1)
  have split (i) (hi : i∈M) : B.left r S (E.input i) ∧ ¬B.left r S (E.input (f i)) ∧ f i∈G.N i := by
    have t := sub hi
    exact ⟨(mem_filter.mp (mem_filter.mp t).1).2,fun h => (valid _ t).2 (mem_filter.mpr ⟨mem_univ _,h⟩),(valid _ t).1⟩
  have cost := B.inject r S G rep M f split sep
  calc
    _ ≤ 4*min A.card (Fintype.card V-A.card) := bal
    _ ≤ 4*(K*U.card) := Nat.mul_le_mul_left _ (G.expansion A)
    _ ≤ 4*(K*((w+1)*(2*(D+1)^2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pack.trans (Nat.mul_le_mul_right _ cost)))
    _ = 8*K*(D+1)^2*(w+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
end
end ProjectedWidth

theorem solution : ProjectedWidth.Lower := by
  exact ProjectedWidth.lower
