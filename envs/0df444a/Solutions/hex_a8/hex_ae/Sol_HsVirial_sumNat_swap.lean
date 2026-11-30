-- Prove2me | solution 1 for HsVirial.sumNat_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:56.225128+00:00
-- url     : https://prove2.me/submissions/ab6fb3fc-c474-48ed-ab5a-4117b6256d82

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_d7.hex_39.Thm_HsVirial_sumNat_replicate_zero
import Theorems.hex_d6.hex_11.Thm_HsVirial_sumNat_map_congr
import Theorems.hex_f1.hex_6b.Thm_HsVirial_sumNat_map_add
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
theorem _root_.solution {X Y : Type} (xs : List X) (ys : List Y)
    (f : X -> Y -> Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (f x)))) =
      sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
      simp [sumNat, sumNat_replicate_zero]
  | cons x xs ih =>
      calc
        sumNat ((x :: xs).map (fun x => sumNat (ys.map (f x)))) =
            sumNat (ys.map (f x)) +
              sumNat (xs.map (fun x => sumNat (ys.map (f x)))) := by
          rfl
        _ = sumNat (ys.map (f x)) +
              sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
          rw [ih]
        _ = sumNat (ys.map (fun y =>
              f x y + sumNat (xs.map (fun x => f x y)))) := by
          symm
          exact sumNat_map_add ys (fun y => f x y)
            (fun y => sumNat (xs.map (fun x => f x y)))
        _ = sumNat (ys.map (fun y =>
              sumNat ((x :: xs).map (fun x => f x y)))) := by
          apply sumNat_map_congr
          intro y
          rfl
end HsVirial
