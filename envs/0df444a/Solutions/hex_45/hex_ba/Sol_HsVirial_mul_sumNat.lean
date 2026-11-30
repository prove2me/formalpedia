-- Prove2me | solution 1 for HsVirial.mul_sumNat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:39.232291+00:00
-- url     : https://prove2.me/submissions/c15cca09-ef0d-458d-9710-9f28253bc3cf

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
theorem _root_.solution {xs : List Nat} (a : Nat) :
    a * sumNat xs = sumNat (xs.map (fun b => a * b)) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp [sumNat, ih, Nat.mul_add]
end HsVirial
