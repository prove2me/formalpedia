-- Prove2me | solution 1 for DynApproxIdx.Main.native_access_errata_catalog_link
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:20:53.904781+00:00
-- url     : https://prove2.me/submissions/6efa1e90-440a-4c72-9554-00aa40ccdaa8

import Definitions.hex_37.hex_2e.Def_DynApproxIdx_Main_NativeErrataCatalogLink

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogLink DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

theorem solution : NativeErrataCatalogLink.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro dir count rank pivot lane r p l rankFit kindFit laneFit rankFit' kindFit' laneFit'
    unfold slot lanes at *
    refine ⟨?_,by omega⟩
    constructor
    · intro same
      refine ⟨by omega,by omega,by omega⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  · intro R base dir count rank pivot lane s input a
    obtain ⟨rankFit,pivotFit,laneFit⟩:=input.length
    obtain ⟨baseFloor,dirFloor,baseFit,dirFit⟩:=input.bounds
    obtain ⟨baseAt,nodeAt,pivotAt,dirAt,laneAt⟩:=input.fields
    have low : 128 ≤ a := by unfold a slot;omega
    have fit : a < R := by unfold a slot;unfold lanes at *;omega
    have offset : (base+4*rank-base)/4=rank := by rw [Nat.add_comm,Nat.add_sub_cancel];simp
    have address : physical.eval s.mem=a := by
      change s.mem 11+8*(2*((s.mem 9-s.mem 8)/4)+s.mem 10)+s.mem 12=_
      rw [baseAt,nodeAt,pivotAt,dirAt,laneAt,offset]
      rfl
    have prior : (reg 9-reg 8 : Expr).small R s.mem :=
      ⟨onReg (by decide) (by omega) nodeAt,onReg (by decide) (by omega) baseAt⟩
    have div : ((reg 9-reg 8)/4 : Expr).small R s.mem :=
      ⟨prior,by change 4<R;omega⟩
    have scale : (2*((reg 9-reg 8)/4) : Expr).small R s.mem :=
      ⟨by change 2<R;omega,div⟩
    have path : (2*((reg 9-reg 8)/4)+reg 10 : Expr).small R s.mem :=
      ⟨scale,onReg (by decide) (by omega) pivotAt⟩
    have cert : physical.small R s.mem :=
      ⟨⟨onReg (by decide) (by omega) dirAt,by change 8<R ∧ _;exact ⟨by omega,path⟩⟩,
        onReg (by decide) (by unfold lanes at laneFit;omega) laneAt⟩
    let u:=s.put 14 a
    have prep : BEval R NativeErrataCatalogLink.bind s 1 u := by
      change BEval _ _ _ _ (s.put 14 a)
      rw [←address]
      exact .set cert
    have got : u.mem 14=a := updateAt _ _ _
    have ptr : (reg 14).small R u.mem := onReg (by decide) fit got
    have ext : Outside 64 ((reg 14).eval u.mem) := by change Outside 64 (u.mem 14);rw [got];exact .inr low
    constructor
    · intro valueFit
      let d:=u.put a (s.mem 13)
      have found : u.mem 13=s.mem 13 := updateAway _ _ _ _ (by decide)
      have store : BEval R (.store (reg 14) (reg 13)) u 1 d := by
        change BEval _ _ _ _ (u.put a (s.mem 13))
        rw [←show (reg 14).eval u.mem=a from got,←show (reg 13).eval u.mem=s.mem 13 from found]
        exact .store ptr ext (onReg (by decide) valueFit found)
      exact ⟨d,.seq prep store,updateAt _ _ _,rfl,rfl,fun i h g=>
        (updateAway _ _ _ _ g).trans (updateAway _ _ _ _ h)⟩
    · intro valueFit
      let d:=u.put 13 (s.mem a)
      have found : u.mem a=s.mem a := updateAway _ _ _ _ (by omega)
      have val : (Expr.load (reg 14)).eval u.mem=s.mem a := by change u.mem (u.mem 14)=s.mem a;rw [got,found]
      have load : BEval R (.set 13 (.load (reg 14))) u 1 d := by
        change BEval _ _ _ _ (u.put 13 (s.mem a))
        rw [←val]
        refine .set ⟨ptr,ext,?_⟩
        change (Expr.load (reg 14)).eval u.mem<R
        rw [val]
        exact valueFit
      exact ⟨d,.seq prep load,updateAt _ _ _,rfl,rfl,fun i h g=>
        (updateAway _ _ _ _ h).trans (updateAway _ _ _ _ g)⟩
  · dsimp [write,NativeErrataCatalogLink.bind,physical,Cmd.room,Expr.need]
    decide
  · dsimp [NativeErrataCatalogLink.read,NativeErrataCatalogLink.bind,physical,Cmd.room,Expr.need]
    decide
