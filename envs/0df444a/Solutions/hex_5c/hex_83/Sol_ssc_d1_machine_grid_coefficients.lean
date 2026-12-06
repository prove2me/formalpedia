-- Prove2me | solution 1 for ssc_d1_machine_grid_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:12.825787+00:00
-- url     : https://prove2.me/submissions/5b7c7cbd-c2dd-4576-aa75-b19dd6965c8f

import Definitions.hex_ca.hex_9d.Def_SscGridFractions
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords

/-- A single-tape machine constructs all exact reduced coefficients of the shifted grid
weight from the unary grid length and the three grid coordinates. -/
theorem solution :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ),0<d ∧ ∀ (a : ℕ) (c h r : Grid a),
      let raw := framed (natWord (2^(a+1))) (framed (natWord c.val) (framed (natWord h.val) (natWord r.val)))
      let input := raw.map Ssc.bit
      ∃ t≤(input.length+2)^d,HaltsUsing M input (fun out=>out=CoefficientList.table BinaryRat.write (gridCoefficients c h r)) t ((input.length+2)^d) := by
  let sound : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let w := argument (0:Fin 1)
  let depth := size (firstWord w)
  let center := size (firstWord (tailWords w))
  let shift := size (firstWord (tailWords (tailWords w)))
  let row := size (tailWords (tailWords (tailWords w)))
  let f := fun raw=>GridFractions.compute (start raw).length (start (rest raw)).length (start (rest (rest raw))).length (rest (rest (rest raw))).length
  let F : Routine (fun s : Store 1=>f (s 0)) := GridFractions.generate sound depth center shift row
  obtain ⟨q,M,d,pos,run⟩ := ssc_tm_binary_function F
  refine ⟨q,M,d,pos,?_⟩; intro a c h r
  simpa only [f,(split ..).1,(split ..).2,lengthNat,GridFractions.correct] using run
    (framed (natWord (2^(a+1))) (framed (natWord c.val) (framed (natWord h.val) (natWord r.val))))
