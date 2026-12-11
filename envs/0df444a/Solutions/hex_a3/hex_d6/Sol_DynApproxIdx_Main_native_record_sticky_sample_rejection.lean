-- Prove2me | solution 1 for DynApproxIdx.Main.native_record_sticky_sample_rejection
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:07.646291+00:00
-- url     : https://prove2.me/submissions/6e1e3b57-f0cd-4a4b-8ca3-b6072fa27208

import Definitions.hex_71.hex_49.Def_DynApproxIdx_Main_NativeStickyRejection

open DynApproxIdx.Main DynApproxIdx.Main.NativeStickyRejection DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem solution : NativeStickyRejection.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R r n old s rFit cellFit nFit atCount bit
    have low : 128 ≤ flagCell := by decide
    have nonzero : 1<R := by omega
    have check : (1 : Expr).small R s.mem ∧ (reg r).small R s.mem :=
      ⟨nonzero,Or.inl rFit,atCount.symm ▸ nFit⟩
    by_cases large : 1 < n
    · let d:=s.put flagCell 1
      have put : BEval R setRejected s 1 d :=
        .store cellFit (Or.inr low) nonzero
      have yes : (1 : Expr).eval s.mem < (reg r).eval s.mem := by change 1 < s.mem r;rw [atCount];exact large
      refine ⟨2,d,le_rfl,.yes check yes put,by simp [d,NatState.put,state,large],rfl,rfl,?_⟩
      intro j neq
      simp [d,NatState.put,Function.update_of_ne neq]
    · have no : (reg r).eval s.mem ≤ (1 : Expr).eval s.mem := by change s.mem r ≤ 1;omega
      exact ⟨1,s,by decide,.no check no (.skip _),by simpa [state,large] using bit,rfl,rfl,fun _ _=>rfl⟩
  · intro old xs
    induction xs generalizing old with
    | nil => simp [after]
    | cons n xs ih =>
      change after (state old n) xs=false ↔ old=false ∧ ∀j∈n::xs,j≤1
      rw [ih]
      simp only [state,Bool.or_eq_false_iff,decide_eq_false_iff_not,List.mem_cons]
      constructor
      · rintro ⟨⟨old,small⟩,tails⟩
        exact ⟨old,fun j h=>h.elim (fun h=>by omega) (tails j)⟩
      · rintro ⟨old,h⟩
        exact ⟨⟨old,by have := h n (by simp);omega⟩,fun j hit=>h j (Or.inr hit)⟩
  · intro r fits
    dsimp [program,setRejected,Cmd.room,Expr.need]
    decide
