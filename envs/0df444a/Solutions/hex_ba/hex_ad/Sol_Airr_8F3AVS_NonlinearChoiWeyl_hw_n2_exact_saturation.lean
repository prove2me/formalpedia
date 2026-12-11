-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.hw_n2_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:41:50.224565+00:00
-- url     : https://prove2.me/submissions/c0b1ca42-c27a-4253-b9f6-9ed2438adaa3

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    (List.finRange 4).all (fun i => decide (det2G (hw2 i) = GInt.one)) = true ∧
    (List.finRange 4).all (fun i =>
      (List.finRange 4).all (fun j =>
        let tr := hsInner2G (hw2 i) (hw2 j)
        decide (tr.normSq = if i = j then 4 else 0))) = true := by decide
