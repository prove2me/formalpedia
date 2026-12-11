-- Prove2me | solution 2 for SunflowerBehrendV2.filter_partition_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:58:48.708035+00:00
-- url     : https://prove2.me/submissions/2685e3d0-0758-4426-9a56-4dde1d66721e

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hp : p x
      · simp [List.length_cons]; omega
      · simp [List.length_cons]; omega
