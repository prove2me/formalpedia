-- Prove2me | solution 1 for HsVirial.nbc_volume_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:33.180006+00:00
-- url     : https://prove2.me/submissions/afa097d4-2139-4a77-a71c-b83930824772

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_d6.hex_11.Thm_HsVirial_sumNat_map_congr
import Theorems.hex_dc.hex_b6.Thm_HsVirial_list_map_map
import Theorems.hex_45.hex_ba.Thm_HsVirial_mul_sumNat
import Theorems.hex_a8.hex_ae.Thm_HsVirial_sumNat_swap
import Theorems.hex_60.hex_37.Thm_HsVirial_indicator_mul_one

set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {X T : Type} (points : List X) (trees : List T)
    (weight : X -> Nat) (region : T -> X -> Bool) :
    pointwiseNbcWeight points trees weight region =
      nbcVolumeSum points trees weight region := by
  unfold pointwiseNbcWeight nbcVolumeSum nbcMultiplicity nbcRegionWeight
  calc
    sumNat (points.map (fun x =>
        weight x * sumNat (trees.map (fun t => indicator (region t x) 1)))) =
      sumNat (points.map (fun x =>
        sumNat (trees.map (fun t =>
          weight x * indicator (region t x) 1)))) := by
      apply sumNat_map_congr
      intro x
      calc
        weight x * sumNat (trees.map (fun t =>
            indicator (region t x) 1)) =
            sumNat ((trees.map (fun t => indicator (region t x) 1)).map
              (fun b => weight x * b)) :=
          mul_sumNat (xs := trees.map (fun t => indicator (region t x) 1))
            (weight x)
        _ = sumNat (trees.map (fun t =>
            weight x * indicator (region t x) 1)) := by
          rw [list_map_map]
    _ = sumNat (trees.map (fun t =>
        sumNat (points.map (fun x =>
          weight x * indicator (region t x) 1)))) := by
        exact sumNat_swap points trees
          (fun x t => weight x * indicator (region t x) 1)
    _ = sumNat (trees.map (fun t =>
        sumNat (points.map (fun x =>
          indicator (region t x) (weight x))))) := by
        apply sumNat_map_congr
        intro t
        apply sumNat_map_congr
        intro x
        exact indicator_mul_one (region t x) (weight x)
end HsVirial
