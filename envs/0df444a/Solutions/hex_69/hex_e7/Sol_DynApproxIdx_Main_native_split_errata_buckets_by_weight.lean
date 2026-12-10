-- Prove2me | solution 1 for DynApproxIdx.Main.native_split_errata_buckets_by_weight
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:35:30.307266+00:00
-- url     : https://prove2.me/submissions/7c1385fb-e211-41c0-8d25-9cc8fb1f3449

import Definitions.hex_6e.hex_da.Def_DynApproxIdx_Main_NativeErrataWeightSplit
import Theorems.hex_75.hex_4b.Thm_DynApproxIdx_Main_native_errata_terminal_binary_search
open DynBrooks DynApproxIdx.Main RangeTree.RAM WeightedGroups NativeTerminalBisect NativeErrataWeightSplit
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem weightCons (b : Item) (bs : List Item) : mass (b::bs)=b.2+mass bs := rfl
private theorem boundsMono (bs : List Item) (i j : ℕ) (le : i ≤ j) : mass (bs.take i) ≤ mass (bs.take j) := by
  induction bs generalizing i j with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp [mass]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.take_succ_cons,weightCons]
        exact Nat.add_le_add_left (ih i j (by omega)) _
private theorem mono (start : ℕ) (bs : List Item) (i j : ℕ) (le : i ≤ j) : prefixWeight start bs i ≤ prefixWeight start bs j :=
  Nat.add_le_add_left (boundsMono bs i j le) _

private theorem prefixSucc (start : ℕ) (bs : List Item) (i : ℕ) (h : i < bs.length) :
    prefixWeight start bs (i+1)=prefixWeight start bs i+bs[i].2 := by
  unfold prefixWeight
  rw [List.take_succ_eq_append_getElem h]
  simp only [mass,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,Nat.add_assoc]

private theorem fieldValue {m : ℕ→ℕ} (tbl start : ℕ) (bs : List Item) (i : ℕ) (hi : i < bs.length)
    (store : NativeNumericFormation.wordsAt m tbl (NativeErrataBuckets.records start bs)) :
    m (tbl+3*i)=bs[i].1 ∧ m (tbl+3*i+1)=prefixWeight start bs i ∧ m (tbl+3*i+2)=bs[i].2 := by
  induction bs generalizing tbl start i with
  | nil => simp at hi
  | cons b bs ih =>
    obtain ⟨k,len⟩:=b
    cases i with
    | zero =>
      have p0 : 0 < (NativeErrataBuckets.records start ((k,len)::bs)).length := by simp [NativeErrataBuckets.records]
      have p1 : 1 < (NativeErrataBuckets.records start ((k,len)::bs)).length := by simp [NativeErrataBuckets.records]
      have p2 : 2 < (NativeErrataBuckets.records start ((k,len)::bs)).length := by simp [NativeErrataBuckets.records]
      exact ⟨by simpa [NativeErrataBuckets.records] using store 0 p0,
        by simpa [NativeErrataBuckets.records,prefixWeight,mass] using store 1 p1,by simpa [NativeErrataBuckets.records] using store 2 p2⟩
    | succ i =>
      have tail : NativeNumericFormation.wordsAt m (tbl+3) (NativeErrataBuckets.records (start+len) bs) := by
        intro j hj
        have whole : 3+j < (NativeErrataBuckets.records start ((k,len)::bs)).length := by
          change 3+j < ([k,start,len]++NativeErrataBuckets.records (start+len) bs).length
          simp;omega
        change _ < ([k,start,len]++NativeErrataBuckets.records (start+len) bs).length at whole
        have heap := store (3+j) whole
        change m (tbl+(3+j))=([k,start,len]++NativeErrataBuckets.records (start+len) bs)[3+j]! at heap
        rw [getElem!_pos ([k,start,len]++NativeErrataBuckets.records (start+len) bs) (3+j) whole,
          List.getElem_append_right (by simp)] at heap
        rw [getElem!_pos (NativeErrataBuckets.records (start+len) bs) j hj]
        simpa [Nat.add_assoc] using heap
      have head : tbl+3*(i+1)=(tbl+3)+3*i := by omega
      have a : tbl+3*(i+1)+1=(tbl+3)+3*i+1 := by omega
      have c : tbl+3*(i+1)+2=(tbl+3)+3*i+2 := by omega
      rw [a,c,head]
      have out:=ih (tbl+3) (start+len) i (by simpa using hi) tail
      exact ⟨out.1,by simpa only [prefixWeight,List.take_succ_cons,weightCons,Prod.snd,Nat.add_assoc] using out.2.1,out.2.2⟩

private theorem comparator (σ table start q : ℕ) (bs : List Item)
    (floor : 128 ≤ table) (extent : table+3*bs.length < cap σ) (weightFit : prefixWeight start bs bs.length < cap σ) (qR : q < cap σ) :
    Comparator (cap σ) 2 bs.length (Ready table start q bs) Held
      (fun i=>decide (q < prefixWeight start bs (i+1))) compareRun := by
  intro s h iFit
  let i:=s.mem 62
  obtain ⟨tableEq,qEq,heap⟩:=h
  have ir : i < cap σ := by dsimp [i] at *;omega
  have it : i+1 ≤ bs.length := by dsimp [i] at *;omega
  have pw := prefixSucc start bs i iFit
  obtain ⟨_,begins,count⟩:=fieldValue table start bs i iFit heap
  have fits : prefixWeight start bs (i+1)<cap σ := (mono _ _ _ _ it).trans_lt weightFit
  have ad (j : ℕ) : (field j).eval s.mem=table+3*i+j := by
    change s.mem 3+3*s.mem 62+j=table+3*i+j;rw [tableEq]
  have fieldFit (j : ℕ) (jh : j ≤ 2) : (field j).small (cap σ) s.mem :=
    ⟨⟨⟨.inl (by decide),tableEq.trans_lt (by omega)⟩,⟨by change 3<cap σ;omega,⟨.inl (by decide),ir⟩⟩⟩,by change j<cap σ;omega⟩
  have high (j : ℕ) : Outside 64 ((field j).eval s.mem) := by rw [ad];exact Or.inr (by omega)
  have exprEq : ending.eval s.mem=prefixWeight start bs (i+1) := by
    change s.mem ((field 1).eval s.mem)+s.mem ((field 2).eval s.mem)=_
    rw [ad,ad,begins,count,←pw]
  have exprFit : ending.small (cap σ) s.mem := by
    refine ⟨⟨fieldFit 1 (by decide),high 1,?_⟩,⟨fieldFit 2 (by decide),high 2,?_⟩⟩
    · rw [ad,begins];omega
    · rw [ad,count];omega
  have ok : (reg 4).small (cap σ) s.mem ∧ ending.small (cap σ) s.mem := ⟨⟨.inl (by decide),qEq.trans_lt qR⟩,exprFit⟩
  let bit := if q < prefixWeight start bs (i+1) then 1 else 0
  let d:=s.put 22 bit
  have protect (j : ℕ) (ne : j≠22) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
  refine ⟨2,d,?_,le_rfl,⟨(protect _ (by decide)).trans tableEq,(protect _ (by decide)).trans qEq,
    fun j hj=>(protect _ (by omega)).trans (heap j hj)⟩,?_,fun j lo up=>protect j (by omega),rfl,rfl,fun j hh=>protect j hh.1⟩
  · by_cases less : q < prefixWeight start bs (i+1)
    · have h : (reg 4).eval s.mem < ending.eval s.mem := by rw [exprEq];exact qEq.trans_lt less
      have thenRun : BEval (cap σ) (.set 22 1) s 1 (s.put 22 1) := .set (by change 1<cap σ;omega)
      simpa only [d,bit,less,if_pos] using (show BEval (cap σ) compareRun s 2 (s.put 22 1) from .yes ok h thenRun)
    · have h : ending.eval s.mem ≤ (reg 4).eval s.mem := by rw [exprEq];exact (Nat.le_of_not_gt less).trans_eq qEq.symm
      have elseRun : BEval (cap σ) (.set 22 0) s 1 (s.put 22 0) := .set (by change 0<cap σ;omega)
      simpa only [d,bit,less,if_false] using (show BEval (cap σ) compareRun s 2 (s.put 22 0) from .no ok h elseRun)
  · simp [d,NatState.put,bit,i]

private theorem seekExact (fuel lo len target : ℕ) (probe : ℕ→Bool) (cap : len < 2^fuel) (low : lo ≤ target) (hi : target ≤ lo+len)
    (ordered : ∀ i,lo ≤ i → i < lo+len → (probe i=true ↔ target ≤ i)) :
    (TerminalPrefixSearch.seek fuel lo len probe).1=target := by
  induction fuel generalizing lo len with
  | zero =>
    have : len=0 := by simpa using cap
    subst len
    simp [TerminalPrefixSearch.seek,show lo=target by omega]
  | succ f ih =>
    cases len with
    | zero => simp [TerminalPrefixSearch.seek,show lo=target by omega]
    | succ d =>
      let half := (d+1)/2
      let j := lo+half
      have l : lo ≤ j := by dsimp [j];omega
      have h : j < lo+(d+1) := by dsimp [j,half];omega
      have rest : j+1+(d-half)=lo+(d+1) := by dsimp [j,half];omega
      rw [pow_succ] at cap
      change (if probe j then TerminalPrefixSearch.seek f lo half probe else TerminalPrefixSearch.seek f (j+1) (d-half) probe).1=target
      by_cases b : probe j
      · have cond := (ordered j l h).mp b
        have eq := ih lo half (by dsimp [half];omega) low cond (fun i a b=>ordered i a (by omega))
        simpa [b] using eq
      · have cond : ¬target ≤ j := fun e=>b ((ordered j l h).mpr e)
        have eq := ih (j+1) (d-half) (by dsimp [half];omega) (by omega) (by omega) (fun i a b=>ordered i (by omega) (by omega))
        simpa [b] using eq

private theorem abstractSplit (bs : List Item) (i q : ℕ) (hi : i < bs.length)
    (left : mass (bs.take i) ≤ q) (right : q < mass (bs.take (i+1))) :
    split bs q=(bs.take i,some bs[i],bs.drop (i+1)) := by
  induction bs generalizing i q with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      have lt : q < b.2 := by simpa [mass] using right
      simp [split,lt]
    | succ i =>
      simp only [List.take_succ_cons,weightCons] at left right
      have le : b.2 ≤ q := by omega
      have tmp := ih i (q-b.2) (by simpa using hi) (by omega) (by omega)
      simp [split,show ¬ q < b.2 by omega,tmp]

theorem solution : NativeErrataWeightSplit.Spec := by
  have room : compareRun.room := by dsimp [compareRun,ending,field,Cmd.room,Expr.need];decide
  refine ⟨?_,?_,abstractSplit,?_⟩
  · intro σ table start q lo width bs s low tableFit weightFit qR region left right data r60 r61
    let test := fun i=>decide (q < prefixWeight start bs (i+1))
    have stable : Stable (Ready table start q bs) := by
      intro u h r lo hi x
      obtain ⟨d,w,m⟩:=h
      have eq (j : ℕ) (ne : j≠r) : (u.put r x).mem j=u.mem j := by simp [NatState.put,Function.update_of_ne ne]
      exact ⟨(eq 3 (by omega)).trans d,(eq 4 (by omega)).trans w,fun j hj=>(eq _ (by omega)).trans (m j hj)⟩
    have cmp : Comparator (cap σ) 2 bs.length (Ready table start q bs) Held test compareRun := comparator σ table start q bs low tableFit weightFit qR
    have size : bs.length < cap σ := by omega
    obtain ⟨n,d,run,cost,count,out,rank0,empty,di,doo,frame,_⟩:=native_errata_terminal_binary_search σ 2 bs.length lo width
      (Ready table start q bs) Held test compareRun s stable (fun _ z=>z.2) cmp data room size r60 r61 region
    have wpos : 0 < width := by
      by_cases hz : width=0
      · simp only [hz,Nat.add_zero] at right;exact False.elim (right.not_ge left)
      · omega
    have existsRank : ∃i,q < prefixWeight start bs (i+1) := ⟨lo+width-1,by simpa [show lo+width-1+1=lo+width by omega] using right⟩
    let rank:=Nat.find existsRank
    have fits : rank < lo+width := by
      have hl := Nat.find_min' existsRank (m:=lo+width-1) (by rwa [show lo+width-1+1=lo+width by omega])
      change rank ≤ lo+width-1 at hl
      omega
    have upright : q < prefixWeight start bs (rank+1) := Nat.find_spec existsRank
    have bottom : lo ≤ rank := by
      by_contra! h
      have near := mono start bs (rank+1) lo (by omega)
      omega
    have lowerRank : prefixWeight start bs rank ≤ q := by
      cases eq : rank with
      | zero => exact (mono _ _ _ _ (by omega)).trans left
      | succ i =>
        by_contra! greater
        have is : q < prefixWeight start bs (i+1) := by simpa [eq] using greater
        have contra := Nat.find_min' existsRank is
        change rank ≤ i at contra
        omega
    have ordered (i : ℕ) (_ : lo ≤ i) (_ : i < lo+width) : test i=true ↔ rank ≤ i := by
      simp only [test,decide_eq_true_eq]
      constructor
      · exact fun h=>Nat.find_min' existsRank h
      · intro le;exact upright.trans_le (mono _ _ _ _ (by omega))
    have p : width+1 ≤ 2^Nat.clog 2 (width+1) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
    have ans := seekExact (Nat.clog 2 (width+1)) lo width rank test (by omega) bottom (by omega) ordered
    refine ⟨n,rank,d,?_,run,bottom,fits,lowerRank,upright,rank0.trans ans,empty,out,di,doo,frame⟩
    omega
  · dsimp [program,NativeTerminalBisect.seek,NativeTerminalBisect.step,NativeTerminalBisect.choose,
      NativeTerminalBisect.upper,compareRun,ending,field,cmds,Cmd.room,Expr.need]
    decide
  · intro m table start bs i hi words
    obtain ⟨key,beginning,count⟩:=fieldValue table start bs i hi words
    exact ⟨key,beginning,count,prefixSucc start bs i hi⟩
