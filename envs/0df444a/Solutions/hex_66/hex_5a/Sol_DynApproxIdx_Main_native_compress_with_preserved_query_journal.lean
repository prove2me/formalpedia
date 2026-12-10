-- Prove2me | solution 1 for DynApproxIdx.Main.native_compress_with_preserved_query_journal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:33.445303+00:00
-- url     : https://prove2.me/submissions/b62e87b1-9545-4b5f-8438-0361cad8f48e

import Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeExecuteJournaledArm
import Theorems.hex_bc.hex_82.Thm_DynApproxIdx_Main_native_execute_substring_compression_job
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeSubstringArmExecution NativeSubstringPassInput NativeSubstringCompression NativeExecuteJournaledArm
open RangeTree.RAM.Expr (reg)
open NativeWeightedRunFormation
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
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩

open NativeWeightedRunFormation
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

private theorem keepHandles (s d : NatState) (p : ℕ) (xs : List ℕ) (lo:128 ≤ p) (h:Handles s.mem p xs)
    (same : ∀j,128 ≤ j → d.mem j=s.mem j) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil=>trivial
  | cons x xs ih=>exact ⟨(same _ (by omega)).trans h.1,ih _ (by omega) h.2⟩
private theorem freshReady (R : ℕ) (a : Invocation) (s d : NatState) (h:a.ready R s)
    (same : ∀j,128 ≤ j → d.mem j=s.mem j) (h62:d.mem 62=s.mem 62) (h63:d.mem 63=s.mem 63) : a.ready R d := by
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,r62,r63,rec,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,bits,fit⟩:=h
  have dt:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near _=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),same _ near])
  have inst:=arrChange rec (m':=d.mem) (fun i near _=>same i (by omega))
  have words:=arrChange hw (m':=d.mem) (fun i near _=>same i (by omega))
  have good2:=good
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good2
  have tables (p : Packet) (hit:p∈a.job.plan.items) := And.intro
    ((same (a.job.plan.widthBase+p.1) (by omega)).trans (plane p hit).1)
    ((same (a.job.plan.sideBase+p.1) (by omega)).trans (plane p hit).2)
  exact ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,h62.trans r62,h63.trans r63,inst,⟨root,words,dt⟩,
    lp,rp,la,rb,lr,rr,le,re,keepHandles _ _ _ _ leftLow lh same,keepHandles _ _ _ _ rightLow rh same,tables,model,widths,bits,fit⟩

private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>
    have h : (filled w x (NumericParsePass.put t x).1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    simp [named,h,ih];omega

theorem solution : NativeExecuteJournaledArm.Spec := by
  refine ⟨?_,?_⟩
  · intro R topLog a s ready cursor limit
    let u:=s.put 18 topLog
    have begin : BEval R NativeExecuteJournaledArm.save s 1 u := by
      change BEval _ _ _ _ (s.put 18 topLog);rw [←cursor];exact .set ⟨Or.inl (by decide),cursor.trans_lt limit⟩
    have changedU (i : ℕ) (no:i≠18) : u.mem i=s.mem i := putEq _ _ _ _ no
    have rdy := freshReady R a s u ready (fun i lo=>changedU _ (by omega)) (changedU _ (by decide)) (changedU _ (by decide))
    obtain ⟨k,w,z,L,kt,wt,tr,output,zi,zo,frame⟩:=native_execute_substring_compression_job.1 R a u rdy
    obtain ⟨_,_,_,_,_,positive,_,_,top,hl,_,_,_,_,heap,space,_⟩:=ready
    obtain ⟨pre,model,spelled,lim,spans',h3,h4,h7,h8,sz,buf,tree⟩:=output
    have not18 : 18∉NativeSubstringArmExecution.changed := by decide
    have rowLimit:=rowCount a.job (fun p h=>(positive p h).1)
    have r18 : z.mem 18=topLog := (frame 18 not18 (.inl (by omega)) ?_ (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)).trans (by simp [u,NatState.put])
    · let d:=z.put 60 topLog
      have reload : BEval R NativeExecuteJournaledArm.reload z 1 d := by
        change BEval _ _ _ _ (z.put 60 topLog);rw [←r18];exact .set ⟨Or.inl (by decide),r18.trans_lt limit⟩
      have unchanged (i : ℕ) (nr:i≠60) : d.mem i=z.mem i := putEq _ _ _ _ nr
      have keepHigh (i : ℕ) (lo:128 ≤ i) := unchanged i (by omega)
      have tree' := optTransport _ z d 50 50 tree le_rfl (unchanged 50 (by decide)) (fun i lo _=>keepHigh i lo)
      have d61 := unchanged 61 (by decide)
      have b : wordsAt d.mem (d.mem 61) (named a.job.w a.job.t a.job.rows) := by
        rw [d61]
        apply arrChange buf
        intro i low hi
        rw [namedLen] at hi
        exact keepHigh i (by omega)
      refine ⟨1+(k+1),w,d,L,by omega,wt,.seq begin (.seq tr reload),?_,by simp [d,NatState.put],zi,zo,?_⟩
      · exact ⟨pre,model,spelled,lim,spans',(keepHigh _ (by omega)).trans h3,(keepHigh _ (by omega)).trans (h4.trans (unchanged _ (by decide)).symm),
          (keepHigh _ (by omega)).trans (h7.trans d61.symm),(keepHigh _ (by omega)).trans h8,by rw [d61];exact sz,b,tree'⟩
      · intro i clear A B C D E F G
        have h18:i≠18 := fun eq=>clear (eq ▸ Finset.mem_insert_self ..)
        have h60:i≠60 := fun eq=>clear (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        have no : i∉NativeSubstringArmExecution.changed := fun h=>clear (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        rw [d61] at B
        exact (unchanged _ h60).trans ((frame i no A B C D E F G).trans (changedU _ h18))
    · have h:=rowLimit
      omega
  · intro mode
    refine ⟨by simp [NativeExecuteJournaledArm.save,Cmd.room,Expr.need],native_execute_substring_compression_job.2 mode,by simp [NativeExecuteJournaledArm.reload,Cmd.room,Expr.need]⟩
