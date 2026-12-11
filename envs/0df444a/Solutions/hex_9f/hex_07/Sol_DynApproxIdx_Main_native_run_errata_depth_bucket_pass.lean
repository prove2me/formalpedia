-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_errata_depth_bucket_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:45:42.461343+00:00
-- url     : https://prove2.me/submissions/28b4aeef-55dc-451e-ad2e-3ed9891717a0

import Definitions.hex_8f.hex_ba.Def_DynApproxIdx_Main_NativeErrataBucketPass
import Theorems.hex_f6.hex_29.Thm_DynApproxIdx_Main_native_step_errata_depth_bucket_pass

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataBucketPass DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
open DynApproxIdx.Main.NativeErrataPayloadInvoke (Header)
open DynApproxIdx.Main.NativeErrataBucketPassStep (Cursor Outside)
open DynApproxIdx.Main.NativeErrataPayloadCommit (record)
open DynApproxIdx.Main.NativeErrataBucketCopies (contents labels Recorded depth)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.WeightedGroups (Item)
set_option maxHeartbeats 1500000

private theorem writtenNext (back edit : Bool) (ref : Key) (dbs : List (List Entry)) (i : ℕ) (ri : i < dbs.length) :
    written back edit ref dbs (i+1)=written back edit ref dbs i+(out back edit ref dbs i).length := by
  have range : i < (counts back edit ref dbs).length := by simpa [counts] using ri
  unfold written
  rw [List.take_succ_eq_append_getElem range,List.sum_append,List.sum_singleton]
  simp [counts,out,List.getElem!_of_getElem? (List.getElem?_eq_getElem ri)]

private theorem sumTakeMono (xs : List ℕ) {i j : ℕ} (h : i ≤ j) : (xs.take i).sum ≤ (xs.take j).sum := by
  have eq : j=i+(j-i) := by omega
  nth_rw 1 [eq]
  rw [List.take_add,List.sum_append]
  exact Nat.le_add_right ..

private theorem productBefore {a b k stride : ℕ} (ab : a < b) (kk : k < stride) :
    stride*a+k < stride*b := by
  have mono:=Nat.mul_le_mul_left stride (show a+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one] at mono
  omega

private theorem dataCarry {a b : NatState} {base : ℕ} {xs : List ℕ}
    (data : wordsAt a.mem base xs) (frame : ∀j < xs.length,b.mem (base+j)=a.mem (base+j)) : wordsAt b.mem base xs :=
  fun j bound=>(frame j bound).trans (data j bound)

private theorem extend {back edit : Bool} {R frame table inTable start bank : ℕ} {h : Header}
    {bs : List Item} {ids : List ℕ} {ref : Key} {dbs : List (List Entry)} {V : NatState→Prop} {s : NatState}
    (input : Input back edit R frame table inTable start bank h bs ids ref dbs V s)
    {i : ℕ} {u v : NatState} (ri : i < bs.length)
    (known : Materialized back edit frame table h bs ref dbs i u)
    (newData : let n:=written back edit ref dbs i
     let rows:=rowAt h.rows n
     let links:=h.links+n
     let vectors:=vectorAt h.vectors h.stride n
     let xs:=out back edit ref dbs i
     v.mem (frame+20)=n+xs.length ∧
       wordsAt v.mem (record table i) [bs[i]!.1,links,xs.length] ∧
       wordsAt v.mem links ((List.range xs.length).map (rowAt rows)) ∧
       ∀ (k : ℕ) (x : Entry) (f : NativeErrataPayload.Form),xs[k]?=some (x,f) →
        Recorded back ref rows links vectors h.stride k x f v)
    (heap : ∀j,128 ≤ j → Outside frame (record table i) (current h (written back edit ref dbs i)) dbs[i]!.length j → v.mem j=u.mem j) :
    Materialized back edit frame table h bs ref dbs (i+1) v := by
  let n:=written back edit ref dbs i
  let reserve:=capacity dbs
  obtain ⟨ft,fr,fl,fv⟩:=input.frameBefore
  obtain ⟨tr,tl,tv⟩:=input.recordsBefore
  obtain ⟨st,sr,sl,sv⟩:=input.scratchBefore
  obtain ⟨rL,lV⟩:=input.packed
  have upper := input.enough i ri
  change h.rows+4*reserve ≤ h.links at rL
  change h.links+reserve ≤ h.vectors at lV
  change n+3*dbs[i]!.length ≤ reserve at upper
  have tableCur : record table i+3 ≤ record table bs.length := by unfold record;omega
  have atNext := writtenNext back edit ref dbs i (by rwa [input.sizes])
  refine ⟨newData.1.trans atNext.symm,?_⟩
  intro j jlt
  by_cases same : j=i
  · subst j
    exact newData.2
  have ji : j < i := by omega
  let w:=written back edit ref dbs j
  let m:=(out back edit ref dbs j).length
  have nextMono : written back edit ref dbs (j+1) ≤ n := sumTakeMono _ (by omega)
  have wNext := writtenNext back edit ref dbs j (by rw [input.sizes];omega)
  have wEnd : w+m ≤ n := by omega
  obtain ⟨origRec,origRefs,origRows⟩:=known.2 j ji
  have preserve (p : ℕ) (above : frame+24 ≤ p) (outside : p < record table i ∨ record table i+3 ≤ p)
      (sp : h.scratch+12 ≤ p)
      (ra : p < h.rows+4*n ∨ h.rows+4*n+4*(3*dbs[i]!.length) ≤ p)
      (la : p < h.links+n ∨ h.links+n+3*dbs[i]!.length ≤ p)
      (va : p < h.vectors+h.stride*n ∨ h.vectors+h.stride*n+h.stride*(3*dbs[i]!.length) ≤ p) :
      v.mem p=u.mem p := by
    apply heap p (by have := input.low;omega)
    refine ⟨Or.inr (by omega),by omega,by omega,by omega,outside,?_,la,?_,Or.inr sp⟩
    · change p < h.rows+4*n ∨ h.rows+4*n+4*(3*dbs[i]!.length) ≤ p
      exact ra
    · change p < h.vectors+h.stride*n ∨ h.vectors+h.stride*n+h.stride*(3*dbs[i]!.length) ≤ p
      exact va
  have belowTable : record table j+3 ≤ record table i := by unfold record;omega
  have tableLo : table ≤ record table j := by unfold record;omega
  have keepRec (p : ℕ) (pL : record table j ≤ p) (pR : p < record table j+3) : v.mem p=u.mem p :=
    preserve p (by omega) (Or.inl (by omega)) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have keepRow (k r : ℕ) (kk : k < m) (rr : r < 4) :
      v.mem (rowAt (rowAt h.rows w) k+r)=u.mem (rowAt (rowAt h.rows w) k+r) := by
    let p:=h.rows+4*w+4*k+r
    change v.mem p=u.mem p
    have low : h.rows ≤ p := by unfold p;omega
    have hi : p < h.rows+4*n := by unfold p;omega
    exact preserve p (by omega) (Or.inr (by omega)) (by omega)
      (Or.inl hi) (Or.inl (by omega)) (Or.inl (by omega))
  have keepLink (k : ℕ) (kk : k < m) : v.mem (h.links+w+k)=u.mem (h.links+w+k) := by
    let p:=h.links+w+k
    have lo : h.links ≤ p := by unfold p;omega
    have hi : p < h.links+n := by unfold p;omega
    exact preserve p (by omega) (Or.inr (by omega)) (by omega)
      (Or.inr (by omega)) (Or.inl hi) (Or.inl (by omega))
  have keepVector (k r : ℕ) (kk : k < m) (rr : r < h.stride) :
      v.mem (vectorAt (vectorAt h.vectors h.stride w) h.stride k+r)=
        u.mem (vectorAt (vectorAt h.vectors h.stride w) h.stride k+r) := by
    let p:=h.vectors+h.stride*w+h.stride*k+r
    change v.mem p=u.mem p
    have low : h.vectors ≤ p := by unfold p;omega
    have hi : p < h.vectors+h.stride*n := by
      have hp := productBefore (a:=w+k) (b:=n) (k:=r) (stride:=h.stride) (by omega) rr
      rw [Nat.mul_add] at hp
      unfold p
      omega
    exact preserve p (by omega) (Or.inr (by omega)) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hi)
  refine ⟨dataCarry origRec (fun k kk=>keepRec _ (by omega) (by change k < 3 at kk;omega)),
    dataCarry origRefs ?_,?_⟩
  · intro k kk
    have bound : k < m := by simpa [m] using kk
    exact keepLink k bound
  · intro k x f atCopy
    have kk : k < m := (List.getElem?_eq_some_iff.mp atCopy).choose
    obtain ⟨lr,hr,vr⟩:=origRows k x f atCopy
    refine ⟨(keepLink k kk).trans lr,?_,?_⟩
    · intro r hrBound
      change r < 4 at hrBound
      exact (keepRow k r kk hrBound).trans (hr r hrBound)
    · intro r vrBound
      have maxLen:=input.fitsVectors j (by omega) k x f atCopy
      have small : r < h.stride := vrBound.trans_le maxLen
      exact (keepVector k r kk small).trans (vr r vrBound)

theorem solution : NativeErrataBucketPass.Spec := by
  constructor
  · intro back edit R frame table inTable start bank h bs ids ref dbs V s input
    have bound:=input.finite
    have eqLen:=input.sizes
    have go (n i : ℕ) (u : NatState) (fuel : bs.length-i=n) (le : i ≤ bs.length)
        (regs : Cursor frame inTable i start bank bs.length u) (valid : V u)
        (made : Materialized back edit frame table h bs ref dbs i u) :
        ∃ (cost : ℕ) (d : NatState),cost ≤ ((dbs.drop i).map (budget h)).sum+1 ∧ BEval R (program back) u cost d ∧
          Cursor frame inTable bs.length start bank bs.length d ∧ Materialized back edit frame table h bs ref dbs bs.length d ∧
          V d ∧ d.input=u.input ∧ d.output=u.output := by
      induction n generalizing i u with
      | zero =>
        have endAt : i=bs.length := by omega
        subst i
        have ri := regs.2.2.1
        have rn := regs.2.2.2.2.2
        have check : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),ri.symm ▸ bound⟩,Or.inl (by decide),rn.symm ▸ bound⟩
        have stop : (reg 44).eval u.mem ≤ (reg 41).eval u.mem := by change u.mem 44 ≤ u.mem 41;rw [ri,rn]
        exact ⟨1,u,by omega,.stop check stop,regs,made,valid,rfl,rfl⟩
      | succ n ih =>
        have lt : i < bs.length := by omega
        obtain ⟨I,ready⟩:=input.decode i lt u regs valid made
        obtain ⟨a,v,ab,next,_,count,regsV,rect,refs,stored,_,vi,vo,heap⟩:=
          native_step_errata_depth_bucket_pass.1 back edit R frame table i inTable start bank
            (current h (written back edit ref dbs i)) bs ids ref dbs[i]! I u ready
        have validV := input.stable i u v valid heap
        have madeV := extend input lt made ⟨count,rect,refs,stored⟩ heap
        obtain ⟨b,d,bb,recurse,final,complete,vd,di,doo⟩:=ih (i+1) v (by omega) (by omega) regsV validV madeV
        have ri := regs.2.2.1
        have rn := regs.2.2.2.2.2
        have check : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),ri.symm ▸ (lt.trans bound)⟩,Or.inl (by decide),rn.symm ▸ bound⟩
        have loop : (reg 41).eval u.mem < (reg 44).eval u.mem := by change u.mem 41 < u.mem 44;rwa [ri,rn]
        refine ⟨1+a+b,d,?_,.more check loop next recurse,final,complete,vd,di.trans vi,doo.trans vo⟩
        have rowsLt : i < dbs.length := by rwa [eqLen]
        rw [List.drop_eq_getElem_cons rowsLt,List.map_cons,List.sum_cons]
        have rowEq : dbs[i]! = dbs[i] := List.getElem!_of_getElem? (List.getElem?_eq_getElem rowsLt)
        change a ≤ (3*(18*h.stride+64)+12)*dbs[i]!.length+43 at ab
        rw [rowEq] at ab
        change 1+a+b ≤ ((3*(18*h.stride+64)+12)*dbs[i].length+44)+((dbs.drop (i+1)).map (budget h)).sum+1
        omega
    obtain ⟨time,d,b,run,final,out,valid,ip,ot⟩:=go bs.length 0 s (by simp) (Nat.zero_le _) input.cursor input.valid
      ⟨by simpa [written] using input.zero,fun j impossible=>by omega⟩
    exact ⟨time,d,by simpa using b,run,final,out,valid,ip,ot⟩
  · intro back
    exact ⟨by decide,native_step_errata_depth_bucket_pass.2 back⟩
