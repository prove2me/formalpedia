-- Prove2me | solution 1 for D4TrialityDuality.d4_foliation_coupling_octahedral_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:12:50.662634+00:00
-- url     : https://prove2.me/submissions/8be97635-0b33-4160-8a11-d526f657f115

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    ((List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        folCouplingEntry a b == (if a == b || a + b == 5 then 0 else 24)))) = true ∧
    (List.range 6).all (fun a => matMul6 (fun _ => 1) a == 96 * 1) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 0 then 1 else if i == 5 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 1 then 1 else if i == 4 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 2 then 1 else if i == 3 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 1 || i == 4 then -1 else 0
      matMul6 v a == -48 * v a) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 2 || i == 3 then -1 else 0
      matMul6 v a == -48 * v a) = true := by
  decide
