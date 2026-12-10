-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_sampled_fringe_pair_output
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:02:05.910134+00:00
-- url     : https://prove2.me/submissions/02b4eae6-3618-48f7-a401-d062ea731686

import Definitions.hex_bd.hex_08.Def_DynApproxIdx_Main_NativePublishFringePair
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open NativeSubstringArmExecution NativeSubstringCompression NativeSubstringJobPair NativeWeightedRunFormation NativeFringeLayerController NativeFringeSlabPlacement
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem keepGet {L L' : List ParseSymbol} (pre : L <+: L') (i : ℕ) (h : i<L.length) : L'[i]?=L[i]? := by
  obtain ⟨suffix,rfl⟩:=pre
  exact List.getElem?_append_left h
private theorem preserveSpells {L L' : List ParseSymbol} (pre : L <+: L') {ids ws} (h : spells L ids ws) : spells L' ids ws := by
  apply h.imp
  intro i x eq
  rw [keepGet pre i (List.getElem?_eq_some_iff.mp eq).1,eq]
private theorem packLength (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp [pack,ih]
private theorem spelledLength {t : Table} {rs : List Item} {L ss : List ParseSymbol} (rel : spells L (pack t rs).1 ss) : rs.length=ss.length := (packLength ..).symm.trans rel.length_eq

private theorem newId (t : Table) (x : Item) (good : valid t) :
    let out:=NumericParsePass.put t x
    valid out.2 ∧ ∀ i,count t ≤ i → i<count out.2 → i=out.1 := by
  cases x with
  | keep id=>exact ⟨good,fun i lo hi=>by change i<count t at hi;omega⟩
  | make k=>
    obtain ⟨ok,_,_,_,cap,_⟩:=ordered_signature_name_interning t k good
    refine ⟨ok,?_⟩
    intro i lo bound
    change i<count (intern t k).2 at bound
    change i=(intern t k).1
    cases hit : (lookup k t).found with
    | none=>rw [show (intern t k).1=count t by simp [intern,hit]];omega
    | some id=>rw [show (intern t k).2=t by simp [intern,hit]] at bound;omega
private theorem coverage (t : Table) (xs : List Item) (good : valid t) (i : ℕ) (lo : count t ≤ i) (hi : i<count (pack t xs).2) : i∈(pack t xs).1 := by
  induction xs generalizing t with
  | nil=>change i<count t at hi;omega
  | cons x xs ih=>
    let out:=NumericParsePass.put t x
    obtain ⟨ok,new⟩:=newId t x good
    change i<count (pack out.2 xs).2 at hi
    change i∈out.1::(pack out.2 xs).1
    by_cases lower : i<count out.2
    · exact List.mem_cons.mpr (Or.inl (new i lo lower))
    · exact List.mem_cons_of_mem _ (ih out.2 ok (by omega) hi)
private theorem readyModel {R : ℕ} (a : Invocation) (s : NatState) (h : a.ready R s) : models a.job.t a.vocab := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩:=h
  exact m
theorem solution : NativePublishFringePair.Spec := by
  intro R wl wr start x y b s u d L L' ready
  dsimp only
  intro out1 pos out2 p9 p10 buf
  let next:=NativeSubstringJobPair.advance b.right (pack b.left.job.t b.left.job.rows).2 L (b.left.job.top+wl) start
  change next.output R wr L' d at out2
  obtain ⟨pre,midModel,spelled,lcap,span1,_,_,_,_,out1Tail,_,_⟩:=out1
  obtain ⟨pre2,model,sp2,rcap,span2,top3,root4,start7,rows8,sz,buf2,tree⟩:=out2
  have heq:=ready.1.1
  have base:=ready.1.2.2.2.1
  have hh : next.header=b.left.header := heq.symm
  have bb : next.job.base=b.left.job.base := base
  have tt : next.job.top+wr=b.left.job.top+(wl+wr) := Nat.add_assoc .. 
  have dt:=optTransport _ d (d.put 50 (d.mem (b.left.header+4))) 50 50 tree le_rfl (by rw [←hh];simpa [NatState.put] using root4)
    (fun i near far=>putEq _ _ _ _ (by omega))
  rw [bb,tt] at dt
  have dims := ready.1
  obtain ⟨_,_,_,_,_,_,sameLast,_,sameDst,_,_,_,_,joint,_⟩:=dims
  have nLeft : b.left.job.rows.length ≤ b.left.job.n := rowCount _ (fun p h=>(ready.2.1.2.2.2.2.2.1 p h).1)
  have rr:=ready.2.2
  obtain ⟨_,_,_,_,_,positive,_⟩:=rr
  have nRight : next.job.rows.length ≤ b.right.job.n := rowCount _ (fun p h=>(positive p h).1)
  have szL:=out1Tail
  change u.mem 61+6*b.left.job.rows.length=b.left.job.last at szL
  change d.mem 61+6*next.job.rows.length=start at sz
  change b.right.job.plan.dst+9*(b.left.job.n+b.right.job.n)≤b.left.job.last at joint
  have common : b.right.job.plan.dst=b.left.job.plan.dst := sameDst
  rw [common] at joint
  have leftWithin : Within b.left (slab b.left start) := by
    change b.left.job.plan.dst ≤ start ∧ start+6*b.left.job.rows.length≤b.left.job.last;omega
  have rightWithin : Within b.left (slab next (d.mem 61)) := by
    change b.left.job.plan.dst ≤ d.mem 61 ∧ d.mem 61+6*next.job.rows.length≤b.left.job.last;omega
  change L'.length≤L.length+b.right.job.n at rcap
  have limit : L'.length≤b.left.vocab.length+(b.left.job.n+b.right.job.n) := by omega
  refine ⟨⟨pre.trans pre2,model,dt,?_,⟨buf,preserveSpells pre2 spelled,span1⟩,⟨buf2,sp2,span2⟩,
    p9,p10.trans (spelledLength spelled),?_,?_,?_⟩,leftWithin,rightWithin,limit⟩
  · rw [←hh];exact top3.trans tt
  · rw [←hh];exact start7
  · rw [←hh];exact rows8.trans (spelledLength sp2)
  · intro i lo hi
    have old:=readyModel b.left s ready.2.1
    by_cases earlier : i<L.length
    · exact Or.inl (coverage _ _ old.1 i (old.2.2.1 ▸ lo) (midModel.2.2.1 ▸ earlier))
    · exact Or.inr (coverage next.job.t next.job.rows midModel.1 i (midModel.2.2.1 ▸ (Nat.le_of_not_gt earlier)) (model.2.2.1 ▸ hi))
