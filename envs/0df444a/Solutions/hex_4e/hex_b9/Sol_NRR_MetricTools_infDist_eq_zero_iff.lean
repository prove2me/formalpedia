-- Prove2me | solution 1 for NRR.MetricTools.infDist_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:49.682936+00:00
-- url     : https://prove2.me/submissions/3fc4adc4-8934-491c-9701-e75a45248e6b

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    {S : Set Z} (hSclosed : IsClosed S) (hSne : S.Nonempty)
    {z : Z} :
    Metric.infDist z S = 0 ↔ z ∈ S :=
  (hSclosed.mem_iff_infDist_zero hSne).symm
end NRR.MetricTools
