-- Prove2me | solution 1 for ssc_d1_machine_rational
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:56.694368+00:00
-- url     : https://prove2.me/submissions/54307042-aacb-4f02-ae90-599a711b2c6c

import Definitions.hex_6b.hex_e1.Def_SscBinaryRat
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords

/-- The four rational operations take polynomially many transitions in the binary operand
lengths. Their outputs are reduced signed numerator and positive denominator records. -/
theorem solution (op : Fin 4) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ),0<d ∧ ∀a b : ℚ,
      let word := (framed (BinaryRat.write a) (BinaryRat.write b)).map Ssc.bit
      let value := (![a+b,a-b,a*b,a/b] : Fin 4→ℚ) op
      ∃ t≤(word.length+2)^d,HaltsUsing M word (fun out=>out=BinaryRat.write value) t ((word.length+2)^d) := by
  let sound : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let input := argument (0:Fin 1)
  let A := BinaryRat.parse sound (firstWord input)
  let B := BinaryRat.parse sound (tailWords input)
  let f := fun (j : Fin 4) (raw : List Bool)=>
    let a := BinaryRat.value (start raw)
    let b := BinaryRat.value (rest raw)
    BinaryRat.write ((![a+b,a-b,a*b,a/b] : Fin 4→ℚ) j)
  let F : ∀j : Fin 4,Routine (fun s : Store 1=>f j (s 0)) :=
    Fin.cases (BinaryRat.add sound A B).word (Fin.cases (BinaryRat.sub sound A B).word
      (Fin.cases (BinaryRat.mul sound A B).word (Fin.cases
        ((BinaryRat.mul sound A (BinaryRat.inv sound B)).word.convert (fun s=>by simp [f,div_eq_mul_inv])) (fun j=>Fin.elim0 j))))
  obtain ⟨q,M,d,pos,run⟩ := ssc_tm_binary_function (F op)
  refine ⟨q,M,d,pos,?_⟩; intro a b
  simpa only [f,(split ..).1,(split ..).2,BinaryRat.read] using run (framed (BinaryRat.write a) (BinaryRat.write b))
