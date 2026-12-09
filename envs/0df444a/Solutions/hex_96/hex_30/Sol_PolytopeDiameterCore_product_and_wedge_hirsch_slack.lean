-- Prove2me | solution 1 for PolytopeDiameterCore.product_and_wedge_hirsch_slack
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:01:22.166111+00:00
-- url     : https://prove2.me/submissions/fbc26346-6262-4faf-beac-5b76ac682df4

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem solution (d1 n1 d2 n2 k : Int) :
    ((n1 + n2) - (d1 + d2) = (n1 - d1) + (n2 - d2)) ∧
    ((n1 + k) - (d1 + k) = n1 - d1) := by
  constructor <;> omega
