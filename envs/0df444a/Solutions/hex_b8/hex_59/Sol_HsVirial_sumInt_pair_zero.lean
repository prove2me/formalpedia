-- Prove2me | solution 1 for HsVirial.sumInt_pair_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:07.716039+00:00
-- url     : https://prove2.me/submissions/77891c1f-3b9a-41bc-b461-7033f8084e55

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {A : Type} (pairs : List (A × A))
    (size : A -> Nat)
    (opposite : forall p : A × A,
      paritySign (size p.1) + paritySign (size p.2) = 0) :
    sumInt (pairs.flatMap (fun p =>
      [paritySign (size p.1), paritySign (size p.2)])) = 0 := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
       simp [sumInt, opposite, ih]
end HsVirial
