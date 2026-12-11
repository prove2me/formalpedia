-- Prove2me | solution 1 for DynApproxIdx.Main.native_advance_query_parse_level
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:30:39.745584+00:00
-- url     : https://prove2.me/submissions/a43205a9-1e36-4a2d-92bf-a2d9e6be01d6

import Definitions.hex_ae.hex_1f.Def_DynApproxIdx_Main_NativeAdvanceQueryLevel

open DynApproxIdx.Main DynApproxIdx.Main.NativeAdvanceQueryLevel DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem solution : NativeAdvanceQueryLevel.Spec := by
  constructor
  · intro R f j s low room fit fAt jAt
    have address : counter.eval s.mem=f+24 := by
      change s.mem 63+24=f+24
      rw [fAt]
    have source : (.load counter : Expr).eval s.mem=j := by
      change s.mem (counter.eval s.mem)=j
      rw [address,jAt]
    have addrFit : counter.small R s.mem := by
      refine ⟨⟨.inl (by decide),fAt.symm ▸ (by omega : f<R)⟩,?_⟩
      change 24<R
      omega
    have high : Outside 64 (counter.eval s.mem) := by
      rw [address]
      exact .inr (by omega)
    have pop : (Expr.load counter+1).eval s.mem=j+1 := by
      change (.load counter : Expr).eval s.mem+1=j+1
      rw [source]
    change BEval R (.store counter (Expr.load counter+1)) s 1 (s.put (f+24) (j+1))
    rw [←address,←pop]
    exact .store addrFit high ⟨⟨addrFit,high,by change (.load counter : Expr).eval s.mem<R;rw [source];omega⟩,
      by change 1<R;omega⟩
  · dsimp [program,counter,Cmd.room,Expr.need]
    decide
