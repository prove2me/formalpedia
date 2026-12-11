-- Prove2me | solution 1 for DynApproxIdx.Main.native_deterministic_execution
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:33.533832+00:00
-- url     : https://prove2.me/submissions/894b3013-14b2-4bc2-8c15-e2ad5a83d063

import Definitions.hex_8a.hex_21.Def_DynApproxIdx_Main_NativeDeterministicExecution

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeDeterministicExecution.Spec := by
  intro R cmd s u v a b left
  induction left generalizing b v with
  | skip => intro run;cases run;exact ⟨rfl,rfl⟩
  | set _ => intro run;cases run;exact ⟨rfl,rfl⟩
  | store _ _ _ => intro run;cases run;exact ⟨rfl,rfl⟩
  | read source _ =>
    intro run
    cases run with
    | read other _ =>
      obtain ⟨rfl,rfl⟩:=List.cons.inj (source.symm.trans other)
      exact ⟨rfl,rfl⟩
  | write _ => intro run;cases run;exact ⟨rfl,rfl⟩
  | seq first rest ihFirst ihRest =>
    intro run
    cases run with
    | seq p q =>
      obtain ⟨rfl,rfl⟩:=ihFirst _ _ p
      obtain ⟨rfl,rfl⟩:=ihRest _ _ q
      exact ⟨rfl,rfl⟩
  | yes _ test body ih =>
    intro run
    cases run with
    | yes _ _ other =>
      obtain ⟨rfl,rfl⟩:=ih _ _ other
      exact ⟨rfl,rfl⟩
    | no _ h _ => omega
  | no _ test body ih =>
    intro run
    cases run with
    | yes _ h _ => omega
    | no _ _ other =>
      obtain ⟨rfl,rfl⟩:=ih _ _ other
      exact ⟨rfl,rfl⟩
  | stop _ test =>
    intro run
    cases run with
    | stop _ _ => exact ⟨rfl,rfl⟩
    | more _ h _ _ => omega
  | more _ test body rest ihBody ihRest =>
    intro run
    cases run with
    | stop _ h => omega
    | more _ _ other next =>
      obtain ⟨rfl,rfl⟩:=ihBody _ _ other
      obtain ⟨rfl,rfl⟩:=ihRest _ _ next
      exact ⟨rfl,rfl⟩
