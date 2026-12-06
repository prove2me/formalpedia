-- Prove2me | solution 1 for ssc_tm_binary_function
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:26.247208+00:00
-- url     : https://prove2.me/submissions/6983f8c0-3c7a-47d5-8974-7a5daaef0bfc

import Definitions.hex_bb.hex_69.Def_SscWordArguments
import Definitions.hex_17.hex_0d.Def_SscBinaryInput
import Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine

open Ssc Ssc.WordCode Ssc.WordCode.WordProcedure Ssc.WordCode.WordFunction Ssc.StackCode

/-- A polynomial word routine with one binary input compiles to a fixed single-tape
machine. Time and tape space include the conversion from the external input alphabet. -/
theorem solution {f : List Bool→List Bool} (F : Routine (fun s : Store 1=>f (s 0))) :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀x : List Bool,
      let input := x.map Ssc.bit
      let N := input.length+2
      ∃ t≤N^D,HaltsUsing M input (fun y=>y=f x) t (N^D) := by
  let R := one F (one (checked BinaryInput.decode) (argument (0:Fin 1)))
  let w := R.width
  let cmd : WordProcedure.Command 1 w := call R.op 0 ![0]
  let embed := Fin.castLEEmb (by omega : 1+w≤w+1)
  let block := Allocation.place embed cmd.code
  have poly := Allocation.polynomial embed cmd.polynomial
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_polynomial_routine block.proc poly
  refine ⟨q,M,D,pos,?_⟩
  intro x
  let input := x.map Ssc.bit
  let N := input.length+2
  have clean : Symbol.blank∉input := by
    intro hit; obtain ⟨b,_,eq⟩ := List.mem_map.mp hit; cases b <;> cases eq
  obtain ⟨t,time,tr⟩ := run N input (by dsimp [N]; omega) (by dsimp [N]; omega) clean
  let s := initialBanks w input
  let i := visible 1 w 0
  have num : embed i=0 := Fin.ext rfl
  have placed : block.proc.result s 0=cmd.code.proc.result (s ∘ embed) i := num ▸ Allocation.atPort embed s _ i
  have logical := congrFun (cmd.result (s ∘ embed)) 0
  have raw : s (embed i)=BinaryInput.pairs x := by rw [num]; rfl
  have args : ((s ∘ embed) ∘ visible 1 w) ∘ (![0] : Fin 1→Fin 1)= ![BinaryInput.pairs x] := by
    funext j; fin_cases j; exact raw
  have eq : block.proc.result s 0=f x := by
    rw [placed,show cmd.code.proc.result (s ∘ embed) i=_ from logical]
    change (Function.update ((s ∘ embed) ∘ visible 1 w) (0:Fin 1) (R.op.eval (((s ∘ embed) ∘ visible 1 w) ∘ (![0] : Fin 1→Fin 1)))) 0=_
    rw [Function.update_self,args,R.runs]
    change f (BinaryInput.decode.eval ![BinaryInput.pairs x])=f x
    rw [BinaryInput.decoded]
  change HaltsUsing M input (fun y=>y=block.proc.result s 0) t (N^D) at tr
  rw [eq] at tr
  exact ⟨t,time,tr⟩
