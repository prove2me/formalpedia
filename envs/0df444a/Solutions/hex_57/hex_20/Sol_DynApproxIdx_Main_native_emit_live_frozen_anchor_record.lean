-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_live_frozen_anchor_record
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:35:06.213791+00:00
-- url     : https://prove2.me/submissions/9a1f16b2-c829-436c-b443-a3650aab3b11

import Definitions.hex_fd.hex_35.Def_DynApproxIdx_Main_NativeEmitFrozenRecord

open DynApproxIdx.Main DynApproxIdx.Main.NativeEmitFrozenRecord DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

theorem solution : NativeEmitFrozenRecord.Spec := by
  constructor
  · intro R src rank dst position ptr active s ready
    obtain ⟨srcFloor,dstFloor,srcFit,dstFit,apart⟩:=ready.region
    obtain ⟨positionFit,ptrFit⟩:=ready.values
    obtain ⟨posAt,aliveAt,srcAt,rankAt,dstAt,ptrAt⟩:=ready.fields
    cases active with
    | false =>
      change s.mem 54=0 at aliveAt
      have guard : (Expr.lit 0).small R s.mem ∧ (reg 54).small R s.mem :=
        ⟨by change 0<R;omega,onReg (by decide) (by omega) aliveAt⟩
      have no : (reg 54).eval s.mem ≤ (Expr.lit 0).eval s.mem := by change s.mem 54≤0;omega
      exact ⟨1,s,by decide,.no guard no (.skip _),by simpa [words] using dstAt,by simp [words,NativeNumericFormation.wordsAt],
        rfl,rfl,fun _ _ _=>rfl⟩
    | true =>
      change s.mem 54=1 at aliveAt
      have guard : (Expr.lit 0).small R s.mem ∧ (reg 54).small R s.mem :=
        ⟨by change 0<R;omega,onReg (by decide) (by omega) aliveAt⟩
      have yes : (Expr.lit 0).eval s.mem < (reg 54).eval s.mem := by change 0<s.mem 54;omega
      let x:=s.put dst position
      let y:=x.put (dst+1) ptr
      let d:=y.put 58 (dst+2)
      have st₁ : BEval R (.store (reg 58) (reg 53)) s 1 x := by
        change BEval _ _ _ _ (s.put dst position)
        rw [←show (reg 58).eval s.mem=dst from dstAt,←show (reg 53).eval s.mem=position from posAt]
        exact .store (onReg (by decide) (by omega) dstAt) (.inr (by change 128 ≤ s.mem 58;omega))
          (onReg (by decide) positionFit posAt)
      have xBase : x.mem 56=src := (updateAway _ _ _ _ (by omega)).trans srcAt
      have xRank : x.mem 57=rank := (updateAway _ _ _ _ (by omega)).trans rankAt
      have xDst : x.mem 58=dst := (updateAway _ _ _ _ (by omega)).trans dstAt
      have addr : (reg 56+reg 57 : Expr).eval x.mem=src+rank := by change x.mem 56+x.mem 57=_;rw [xBase,xRank]
      have ptrX : x.mem (src+rank)=ptr := (updateAway _ _ _ _ (by omega)).trans ptrAt
      have refVal : reference.eval x.mem=ptr := by
        change x.mem ((reg 56+reg 57 : Expr).eval x.mem)=_
        rw [addr,ptrX]
      have slotVal : (reg 58+1 : Expr).eval x.mem=dst+1 := by change x.mem 58+1=_;rw [xDst]
      have st₂ : BEval R (.store (reg 58+1) reference) x 1 y := by
        change BEval _ _ _ _ (x.put (dst+1) ptr)
        rw [←refVal,←slotVal]
        refine .store ⟨onReg (by decide) (by omega) xDst,by change 1<R;omega⟩
          (by rw [slotVal];exact .inr (by omega))
          ⟨⟨onReg (by decide) (by omega) xBase,onReg (by decide) (by omega) xRank⟩,?_,?_⟩
        · rw [addr];exact .inr (by omega)
        · change reference.eval x.mem<R;rw [refVal];exact ptrFit
      have yDst : y.mem 58=dst := (updateAway _ _ _ _ (by omega)).trans xDst
      have st₃ : BEval R (.set 58 (reg 58+2)) y 1 d := by
        change BEval _ _ _ _ (y.put 58 (dst+2))
        rw [←show (reg 58+2 : Expr).eval y.mem=dst+2 by change y.mem 58+2=_;rw [yDst]]
        exact .set ⟨onReg (by decide) (by omega) yDst,by change 2<R;omega⟩
      refine ⟨4,d,le_rfl,.yes guard yes (.seq st₁ (.seq st₂ st₃)),updateAt _ _ _,?_,rfl,rfl,?_⟩
      · intro i hi
        have h : i=0 ∨ i=1 := by change i<2 at hi;omega
        rcases h with rfl|rfl
        · exact (updateAway _ _ _ _ (by omega)).trans ((updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _))
        · exact (updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _)
      · intro i outside high
        change i < dst ∨ dst+2 ≤ i at high
        exact (updateAway _ _ _ _ outside).trans ((updateAway _ _ _ _ (by omega)).trans (updateAway _ _ _ _ (by omega)))
  · dsimp [program,append,reference,Cmd.room,Expr.need]
    decide
