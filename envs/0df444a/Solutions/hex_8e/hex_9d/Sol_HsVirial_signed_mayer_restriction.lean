-- Prove2me | solution 1 for HsVirial.signed_mayer_restriction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:11.853075+00:00
-- url     : https://prove2.me/submissions/1ed4f4e0-84aa-457b-96ee-1a100a415987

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
theorem _root_.solution {E : Type}
    (graphs : List (List E)) (connected : List E -> Bool)
    (active : E -> Bool) :
    signedMayerSum graphs connected active =
      activeGraphSum graphs connected active := by
  induction graphs with
  | nil => rfl
  | cons graph rest ih =>
      cases h : allActive active graph with
      | false =>
          simp [signedMayerSum, activeGraphSum, signedMayerTerm,
            sumInt, h]
          exact ih
      | true =>
          simp [signedMayerSum, activeGraphSum, signedMayerTerm,
            sumInt, h]
          exact ih
end HsVirial
