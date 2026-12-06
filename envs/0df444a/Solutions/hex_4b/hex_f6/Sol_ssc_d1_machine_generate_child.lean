-- Prove2me | solution 1 for ssc_d1_machine_generate_child
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:21:30.297439+00:00
-- url     : https://prove2.me/submissions/0d7f545f-4fc8-4076-a5f9-dede9f8495ea

import Definitions.hex_fd.hex_9c.Def_SscChildGeneration
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
import Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients

open Ssc Ssc.D1

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧
      ∀ {l r e a d k p : ℕ} (S : PacketBirth.Data l r e a d k p)
        (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e)) (ld : Fin l→List Bool) (rd : Fin r→List Bool)
        (lr : ∀v,∀j∈lp v,S.L.rowSide j=S.B.leftColors v) (rr : ∀v,∀j∈rp v,S.L.colSide j=S.B.rightColors v),
        packetCopies e a*4096^a*2^a≤3*e →
        let word := (ChildGeneration.request (ChildRows.dir lp rp ld rd) (ChildGeneration.base S)).map Ssc.bit
        ∃steps≤(word.length+2)^D,HaltsUsing M word (fun out=>out=ChildShape.expected S.B lp rp ld rd lr rr (ChildGeneration.labels S))
          steps ((word.length+2)^D) := by
  let sound : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  obtain ⟨q,M,D,pos,eval⟩ := ssc_tm_binary_function (f:=ChildGeneration.run) (ChildGeneration.machine sound)
  refine ⟨q,M,D,pos,?_⟩; intro l r e a d k p S lp rp ld rd lr rr room
  have odd : PacketWeights.Integral a := fun c h r=>GridSample.gridOdd c h r (integralPortShift c h (some r))
    ((ssc_d1_grid_coefficients c h r).trans (ssc_d1_integral_port c h r).symm)
  have run := eval (ChildGeneration.request (ChildRows.dir lp rp ld rd) (ChildGeneration.base S))
  rw [ChildGeneration.result S ssc_d1_tower_arithmetic odd lp rp ld rd lr rr room] at run
  exact run
