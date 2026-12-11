-- Prove2me | solution 1 for DynApproxIdx.Main.native_retain_errata_frame_pointer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:53.385224+00:00
-- url     : https://prove2.me/submissions/1e11c7ac-1c23-4ad3-8deb-fd08c3b330aa

import Definitions.hex_ff.hex_87.Def_DynApproxIdx_Main_NativeErrataWithFrame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataWithFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem solution : NativeErrataWithFrame.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R cell ptr s lo hi fit base
    let d:=s.put cell ptr
    have run : BEval R (save cell) s 1 d := by
      have body : BEval R (save cell) s 1 (s.put cell (s.mem 63)) :=
        .store hi (Or.inr lo) ⟨Or.inl (by decide),base.symm ▸ fit⟩
      simpa only [base] using body
    exact ⟨d,run,by simp [d,NatState.put],by simpa [d,NatState.put,Function.update_of_ne (by omega : 63≠cell)] using base,
      rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩
  · intro R cell ptr s lo hi fit base
    let d:=s.put 63 ptr
    have run : BEval R (recover cell) s 1 d := by
      have body : BEval R (recover cell) s 1 (s.put 63 (s.mem cell)) := .set ⟨hi,Or.inr lo,base.symm ▸ fit⟩
      simpa only [base] using body
    exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩
  · intro cell body room
    exact ⟨by dsimp [save,Cmd.room,Expr.need];decide,room,by dsimp [recover,Cmd.room,Expr.need];decide⟩
