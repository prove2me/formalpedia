-- Prove2me | solution 1 for ssc_d1_machine_rational_residue
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:25.369066+00:00
-- url     : https://prove2.me/submissions/41392049-5654-4e96-8518-7512faa826f2

import Definitions.hex_d4.hex_49.Def_SscTotalResidue
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (p : ℕ) (x : ℚ),
      let word := (framed (natWord p) (BinaryRat.write x)).map Ssc.bit
      ∃ t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=ResidueFunction.write p (rationalResidue p x)) t ((word.length+2)^D) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let f := fun x : List Bool=>ResidueFunction.write (start x).length (rationalResidue (start x).length (BinaryRat.value (rest x)))
  let X := argument (0:Fin 1)
  let F : Routine (fun s : Store 1=>f (s 0)) := TotalResidue.rational alu (size (firstWord X)) (BinaryRat.parse alu (tailWords X))
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_binary_function (f:=f) F
  refine ⟨q,M,D,pos,?_⟩; intro p x
  have val : f (framed (natWord p) (BinaryRat.write x))=ResidueFunction.write p (rationalResidue p x) := by
    unfold f
    rw [(split (natWord p) (BinaryRat.write x)).1,(split (natWord p) (BinaryRat.write x)).2,lengthNat,BinaryRat.read]
  simpa only [val] using run (framed (natWord p) (BinaryRat.write x))
