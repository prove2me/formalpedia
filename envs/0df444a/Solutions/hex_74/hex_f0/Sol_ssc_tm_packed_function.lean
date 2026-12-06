-- Prove2me | solution 1 for ssc_tm_packed_function
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:59.201934+00:00
-- url     : https://prove2.me/submissions/fb895fab-ab9d-474d-a15d-ee7d01970ea1

import Definitions.hex_6e.hex_70.Def_SscWordInputs
import Definitions.hex_26.hex_2a.Def_SscWordBounded
import Definitions.hex_1c.hex_11.Def_SscPackingScore
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution {n : ℕ} {f : Store n→List Bool} (F : Routine f) :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ s : Store n,
      let word := (packed s).map Ssc.bit
      ∃t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=f s) t ((word.length+2)^D) := by
  let unpack := fun (x : List Bool) (j : Fin n)=>PackingPair.index j.val x
  let run := fun x=>f (unpack x)
  let program : Routine (fun s : Store 1=>run (s 0)) :=
    compose (f:=f) (g:=fun j (s : Store 1)=>unpack (s 0) j) F
      (fun j=>selectWord (argument (0:Fin 1)) (constant j.val))
  obtain ⟨q,M,D,pos,exec⟩ := ssc_tm_binary_function (f:=run) program
  refine ⟨q,M,D,pos,?_⟩; intro s
  have eq : unpack (packed s)=s := funext (PackingScore.atIndex s)
  have same : run (packed s)=f s := congrArg f eq
  simpa only [same] using exec (packed s)
