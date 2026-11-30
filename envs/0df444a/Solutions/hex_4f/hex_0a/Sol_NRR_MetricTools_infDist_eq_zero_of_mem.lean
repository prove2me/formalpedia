-- Prove2me | solution 1 for NRR.MetricTools.infDist_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:38.613227+00:00
-- url     : https://prove2.me/submissions/c9bd7a60-c3ca-4935-a342-2846bf665d1c

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    {S : Set Z} {z : Z} (hz : z ∈ S) :
    Metric.infDist z S = 0 :=
  Metric.infDist_zero_of_mem hz
end NRR.MetricTools
