-- Prove2me | solution 1 for ssc_d1_machine_hermite_term
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:16.971832+00:00
-- url     : https://prove2.me/submissions/490c825e-3e93-4428-9c75-f98afb569aa5

import Definitions.hex_ff.hex_3e.Def_SscHermiteTerm
import Theorems.hex_6b.hex_f9.Thm_ssc_d1_hermite_origin
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_74.hex_f0.Thm_ssc_tm_packed_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (a u m p i : ℕ) (c t : Grid a)
      (data : ∀j : Grid a,ℕ→ZMod (2^nodePrecision u m p j)),
      let h := (3*m+u-1)/u
      let row := HermiteQuotient.dataWord (HermiteIndices.degree u h t.val) (data t)
      let word := (packed (![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord t.val,natWord i,row] : Store 7)).map Ssc.bit
      ∃ steps≤(word.length+2)^D,HaltsUsing M word (fun out=>out=BinaryRat.write (RationalJet.gridTerm c u m p data t i))
        steps ((word.length+2)^D) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let f := fun s : Store 7=>BinaryRat.write (HermiteTerm.term (s 0).length (s 1).length (s 2).length (s 3).length
    (s 4).length (s 5).length (s 6))
  let A := fun j : Fin 7=>size (argument j)
  let F : Routine f := (HermiteTerm.routine alu (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (argument 6)).word
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_packed_function F
  refine ⟨q,M,D,pos,?_⟩; intro a u m p i c t data
  let h := (3*m+u-1)/u
  let row := HermiteQuotient.dataWord (HermiteIndices.degree u h t.val) (data t)
  let s : Store 7 := ![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord t.val,natWord i,row]
  let alg : JetProduct.Sound := fun x y D E=>⟨(ssc_d1_fraction_operations x y D E).2.1,(ssc_d1_fraction_operations x y D E).2.2.2⟩
  let add : JetUnits.Sound := fun x y D=>⟨(ssc_d1_fraction_operations x y D D).1,(ssc_d1_fraction_operations x y D D).2.2.1⟩
  have val : f s=BinaryRat.write (RationalJet.gridTerm c u m p data t i) := by
    change BinaryRat.write (HermiteTerm.term (natWord (2^(a+1))).length (natWord c.val).length (natWord u).length
      (natWord h).length (natWord t.val).length (natWord i).length row)=_
    simp only [lengthNat]
    exact congrArg BinaryRat.write (HermiteTerm.correct ssc_d1_grid_fraction alg add ssc_d1_hermite_origin
      c t u m p i data row (HermiteQuotient.readData _ _))
  simpa only [val] using run s
