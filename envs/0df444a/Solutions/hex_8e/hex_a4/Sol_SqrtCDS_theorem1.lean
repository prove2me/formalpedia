-- Prove2me | solution 1 for SqrtCDS.theorem1
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:49:52.936722+00:00
-- url     : https://prove2.me/submissions/6ef02a18-6887-4619-a3e9-e98cac75b1aa

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Theorems.hex_06.hex_06.Thm_SqrtCDS_classicalCDS
import Theorems.hex_a4.hex_a1.Thm_SqrtCDS_quantumBit
import Theorems.hex_7e.hex_cf.Thm_SqrtCDS_quantumQubit
import Theorems.hex_e9.hex_54.Thm_SqrtCDS_routing



open SqrtCDS

theorem solution : SqrtCDS.Theorem1 :=
  ⟨classicalCDS, quantumBit, quantumQubit, routing⟩
