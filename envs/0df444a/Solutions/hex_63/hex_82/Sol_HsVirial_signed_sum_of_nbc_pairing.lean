-- Prove2me | solution 1 for HsVirial.signed_sum_of_nbc_pairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:33.890619+00:00
-- url     : https://prove2.me/submissions/511fa650-1cdf-4914-bc95-ecd6f44db67f

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_0f.hex_7f.Thm_HsVirial_sumInt_append
import Theorems.hex_b8.hex_59.Thm_HsVirial_sumInt_pair_zero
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
theorem _root_.solution {A : Type} (P : NBCPairing A) :
    signedList P.all P.size = signedList P.good P.size := by
  unfold signedList
  rw [P.decomposition]
  rw [List.map_append]
  rw [sumInt_append]
  have hbad := sumInt_pair_zero P.badPairs P.size P.opposite
  have hbad_map :
      sumInt ((P.badPairs.flatMap (fun p => [p.1, p.2])).map
        (fun a => paritySign (P.size a))) = 0 := by
    rw [List.map_flatMap]
    exact hbad
  rw [hbad_map]
  simp
end HsVirial
