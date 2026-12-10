-- Prove2me | solution 1 for DynApproxIdx.Main.native_group_sorted_numeric_errata_tags
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:45:53.504701+00:00
-- url     : https://prove2.me/submissions/b61e00ab-3b52-42e3-b892-c8893ecedc77

import Definitions.hex_5a.hex_1e.Def_DynApproxIdx_Main_NativeGroupNumericTags
import Theorems.hex_7b.hex_d7.Thm_DynApproxIdx_Main_native_group_static_errata_buckets

open DynApproxIdx.Main DynApproxIdx.Main.NativeGroupNumericTags DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem addVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem+f.eval s.mem=a+b
  rw [l.1,r.1]

private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem bucketLaw (xs : List ℕ) (sorted : xs.Pairwise (·≤·)) :
    NativeErrataBuckets.tags (buckets xs)=xs ∧ NativeErrataBuckets.Good (buckets xs) := by
  have ord : (entries xs).Pairwise (fun a b=>key a≤key b) := by
    simpa [entries,key,List.pairwise_map] using sorted
  have law:=native_group_static_errata_buckets.2.2 key (entries xs) ord
  simpa [buckets,entries,key,List.map_map,Function.comp_def] using law

private theorem bucketCount (bs : List WeightedGroups.Item) (pos : ∀j∈bs,0<j.2) : bs.length ≤ (NativeErrataBuckets.tags bs).length := by
  induction bs with
  | nil => simp [NativeErrataBuckets.tags]
  | cons j js ih =>
    have positive:=pos j (List.mem_cons_self ..)
    have tail:=ih (fun a ha=>pos a (List.mem_cons_of_mem _ ha))
    simp [NativeErrataBuckets.tags] at tail ⊢
    omega

private theorem prepare {R g src dst : ℕ} {xs : List ℕ} (s : NatState) (input : Input R g src dst xs s) :
    ∃ d,BEval R setup s 3 d ∧ d.mem 0=src ∧ d.mem 1=src+xs.length ∧ d.mem 3=dst ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,128 ≤ j → d.mem j=s.mem j) ∧
      ∀j,j ∉ NativeGroupNumericTags.scratch → d.mem j=s.mem j := by
  let u:=s.put 0 src
  let w:=u.put 1 (src+xs.length)
  let d:=w.put 3 dst
  have srcR:=input.sourceHigh
  have dstR:=input.destHigh
  have a : BEval R (.set 0 (reg 18)) s 1 u := putValue (regVal s 18 src (by decide) input.array (by omega))
  have b : BEval R (.set 1 (reg 18+reg 1)) u 1 w :=
    putValue (addVal (regVal u 18 src (by decide) input.array (by omega)) (regVal u 1 xs.length (by decide) input.count (by omega)))
  have whereDst : w.mem (g+33)=dst := by
    have low:=input.low
    simpa [w,u,NatState.put,Function.update_of_ne (by omega : g+33≠0),Function.update_of_ne (by omega : g+33≠1)] using input.destination
  have c : BEval R (.set 3 (value 33)) w 1 d :=
    putValue (stored w 33 dst input.base input.low (by have := input.room;omega) whereDst (by omega))
  refine ⟨d,.seq a (.seq b (.seq c (.skip _))),
    by simp [d,w,u,NatState.put],by simp [d,w,NatState.put],by simp [d,NatState.put],rfl,rfl,?_,?_⟩
  · intro j hj
    simp [d,w,u,NatState.put,Function.update_of_ne (by omega : j≠0),Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠3)]
  · intro j safe
    have ne (r : ℕ) (h : r ∈ NativeGroupNumericTags.scratch) : j≠r := fun eq=>safe (eq ▸ h)
    simp [d,w,u,NatState.put,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),
      Function.update_of_ne (ne 3 (by decide))]

private def StoreInvariant (P : (ℕ→ℕ)→Prop) : Cmd→Prop
  | .skip | .write _ => True
  | .set r e => ∀m,P m → P (Function.update m r (e.eval m))
  | .read r => ∀m a,P m → P (Function.update m r a)
  | .store a e => ∀m,P m → P (Function.update m (a.eval m) (e.eval m))
  | .seq x y | .ifLt _ _ x y => StoreInvariant P x ∧ StoreInvariant P y
  | .whileLt _ _ body => StoreInvariant P body

private theorem carryInvariant {R P c s d n} (run : BEval R c s n d) (safe : StoreInvariant P c)
    (start : P s.mem) : P d.mem := by
  induction run with
  | skip => exact start
  | set _ => exact safe _ start
  | read _ _ => exact safe _ _ start
  | store _ _ _ => exact safe _ start
  | write _ => exact start
  | seq _ _ a b => exact b safe.2 (a safe.1 start)
  | yes _ _ _ a => exact a safe.1 start
  | no _ _ _ a => exact a safe.2 start
  | stop _ _ => exact start
  | more _ _ _ _ a b => exact b safe (a safe start)

private theorem preserveRegister {R n s d} (run : BEval R NativeErrataBuckets.program s n d) (low : 128 ≤ s.mem 3)
    (j : ℕ) (jLow : j < 64) (safe : j ∉ NativeGroupNumericTags.scratch) : d.mem j=s.mem j := by
  let P := fun (m : ℕ→ℕ)=>128 ≤ m 3 ∧ m j=s.mem j
  have preserveOther (r : ℕ) (inScratch : r ∈ NativeGroupNumericTags.scratch) (ne : r≠3)
      (m : ℕ→ℕ) (v : ℕ) (ok : P m) : P (Function.update m r v) := by
    have same : j≠r := fun eq=>safe (eq ▸ inScratch)
    exact ⟨by simpa [Function.update_of_ne ne.symm] using ok.1,by simpa [Function.update_of_ne same] using ok.2⟩
  have preserveHeap (m : ℕ→ℕ) (a v : ℕ) (high : 128≤a) (start : P m) : P (Function.update m a v) :=
    ⟨by simpa [Function.update_of_ne (by omega : 3≠a)] using start.1,
      by simpa [Function.update_of_ne (by omega : j≠a)] using start.2⟩
  have good : StoreInvariant P NativeErrataBuckets.program := by
    dsimp only [NativeErrataBuckets.program,NativeErrataBuckets.step,NativeErrataBuckets.setup,NativeErrataBuckets.scan,
      NativeErrataBuckets.advance,NativeErrataBuckets.save,cmds,List.foldr,incr,StoreInvariant]
    repeat' first | apply And.intro | exact True.intro
    all_goals first
      | intro m hm
        exact preserveOther _ (by decide) (by decide) m _ hm
      | intro m hm
        apply preserveHeap _ _ _ ?_ hm
        change 128 ≤ m 3+_
        have h := hm.1
        omega
      | intro m hm
        exact preserveHeap _ _ _ hm.1 hm
      | intro m hm
        have j3 : j≠3 := fun e=>safe (e ▸ (by decide : 3 ∈ NativeGroupNumericTags.scratch))
        have bound : 128 ≤ m 3+3 := by have := hm.1;omega
        exact ⟨by simpa [P,Expr.eval,Op.nat] using bound,
          by simpa [Function.update_of_ne j3] using hm.2⟩
  exact (carryInvariant run good ⟨low,rfl⟩).2

theorem solution : NativeGroupNumericTags.Spec := by
  constructor
  · intro R g src dst xs s sorted input
    obtain ⟨tags,good⟩:=bucketLaw xs sorted
    let bs:=buckets xs
    have groups : bs.length ≤ xs.length := by simpa [bs,tags] using bucketCount bs good.1
    have each (z : WeightedGroups.Item) (mem : z∈bs) : z.1<R := by
      apply input.values
      rw [←tags]
      apply List.mem_flatMap.mpr
      refine ⟨z,mem,?_⟩
      simp [Nat.ne_of_gt (good.1 z mem)]
    have fit : NativeErrataBuckets.Fits R src (src+xs.length) dst bs := by
      refine ⟨input.sourceLow,input.destLow,?_,input.sourceHigh,?_,?_,each⟩
      · rw [show NativeErrataBuckets.tags bs=xs from tags]
      · have := input.destHigh;omega
      · have := input.separate;omega
    obtain ⟨u,prep,at0,at1,at3,ip,ot,preserve,preserveLow⟩:=prepare s input
    have loaded : wordsAt u.mem src (NativeErrataBuckets.tags bs) := by
      rw [show NativeErrataBuckets.tags bs=xs from tags]
      intro j hf
      exact (preserve (src+j) (by have := input.sourceLow;omega)).trans (input.source j hf)
    obtain ⟨n,d,nb,run,_,_,next,out,di,doo,frame⟩:=native_group_static_errata_buckets.1 R src (src+xs.length) dst bs u
      fit good at0 at1 at3 loaded
    refine ⟨3+n,d,?_,.seq prep run,good,tags,groups,out,next,di.trans ip,doo.trans ot,?_,?_⟩
    · rw [show NativeErrataBuckets.tags bs=xs from tags] at nb
      omega
    · intro j low safe
      exact (frame j low safe).trans (preserve j low)
    · intro j small safe
      exact (preserveRegister run (by rw [at3];exact input.destLow) j small safe).trans (preserveLow j safe)
  · have prep : setup.room := by
      dsimp [setup,value,slot,cmds,Cmd.room,Expr.need]
      decide
    exact ⟨prep,native_group_static_errata_buckets.2.1⟩
