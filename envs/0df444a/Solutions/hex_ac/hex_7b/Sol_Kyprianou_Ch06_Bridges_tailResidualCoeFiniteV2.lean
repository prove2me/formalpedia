-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualCoeFiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:14:32.126681+00:00
-- url     : https://prove2.me/submissions/b1a5d865-160a-4477-8a20-b943289ec4df

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega)
    (hfin : life w ≠ ⊤) :
    (if life w = ⊤ then (⊤ : WithTop NNReal) else ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal)) =
    ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal) := by
  exact if_neg hfin
