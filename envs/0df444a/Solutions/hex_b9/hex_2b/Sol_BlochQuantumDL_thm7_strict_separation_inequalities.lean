-- Prove2me | solution 1 for BlochQuantumDL.thm7_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:05:12.127652+00:00
-- url     : https://prove2.me/submissions/99c81321-5eba-4f08-aa6e-9bbf138aa5bd

import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG

theorem solution :
    (1 < 3 ∧ 2 < 4) ∧
    (5 < 6 ∧ 4 < 5) ∧
    (1 < 2 ∧ 5 < 6) ∧
    (3 < 4 ∧ 4 < 8) := by
  decide
