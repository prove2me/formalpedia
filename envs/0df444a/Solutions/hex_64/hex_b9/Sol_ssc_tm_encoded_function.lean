-- Prove2me | solution 1 for ssc_tm_encoded_function
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:41.955017+00:00
-- url     : https://prove2.me/submissions/86dfe2fa-e9c4-4e0a-b1fe-5cf3c8cd9b62

import Definitions.hex_97.hex_1b.Def_SscWordFunction
import Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine

open Ssc Ssc.WordCode Ssc.WordCode.WordProcedure Ssc.WordCode.WordFunction Ssc.StackCode

/-- Realize a polynomial word function on the two-bit representation of an external tape
word. The input may contain the separator used by the network and graph encodings. -/
theorem solution {f : List Bool→List Bool} (F : Routine (fun s : Store 1=>f (s 0))) :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀x : List Symbol,Symbol.blank∉x →
      let N := x.length+2
      ∃ t≤N^D,HaltsUsing M x (fun y=>y=f (x.flatMap symbolBits)) t (N^D) := by
  let w := F.width
  let cmd : WordProcedure.Command 1 w := call F.op 0 ![0]
  let embed := Fin.castLEEmb (by omega : 1+w≤w+1)
  let block := Allocation.place embed cmd.code
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_polynomial_routine block.proc (Allocation.polynomial embed cmd.polynomial)
  refine ⟨q,M,D,pos,?_⟩
  intro x clean
  let N := x.length+2
  obtain ⟨t,time,tr⟩ := run N x (by dsimp [N]; omega) (by dsimp [N]; omega) clean
  let s := initialBanks w x
  let i := visible 1 w 0
  have num : embed i=0 := Fin.ext rfl
  have placed : block.proc.result s 0=cmd.code.proc.result (s ∘ embed) i := num ▸ Allocation.atPort embed s _ i
  have logical := congrFun (cmd.result (s ∘ embed)) 0
  have raw : s (embed i)=x.flatMap symbolBits := by rw [num]; rfl
  have eq : block.proc.result s 0=f (x.flatMap symbolBits) := by
    rw [placed,show cmd.code.proc.result (s ∘ embed) i=_ from logical]
    change (Function.update ((s ∘ embed) ∘ visible 1 w) (0:Fin 1) (F.op.eval (((s ∘ embed) ∘ visible 1 w) ∘ (![0] : Fin 1→Fin 1)))) 0=_
    rw [Function.update_self,F.runs]
    exact congrArg f raw
  change HaltsUsing M x (fun y=>y=block.proc.result s 0) t (N^D) at tr
  rw [eq] at tr
  exact ⟨t,time,tr⟩
