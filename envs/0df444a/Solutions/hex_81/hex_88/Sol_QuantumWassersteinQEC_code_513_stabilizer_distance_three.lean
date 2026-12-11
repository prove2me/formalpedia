-- Prove2me | solution 1 for QuantumWassersteinQEC.code_513_stabilizer_distance_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:49:11.999049+00:00
-- url     : https://prove2.me/submissions/936707ac-c1d6-439c-b1c3-2bbec74b3ef8

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    gens513.all (fun g1 => gens513.all (fun g2 => sympInner 5 g1.1 g1.2 g2.1 g2.2 == 0)) = true ∧
    (List.range 32).all (fun x =>
      (List.range 32).all (fun z =>
        let w := pauliWeight 5 x z
        if w == 1 || w == 2 then
          gens513.any (fun g => sympInner 5 x z g.1 g.2 == 1)
        else true)) = true := by
  decide
