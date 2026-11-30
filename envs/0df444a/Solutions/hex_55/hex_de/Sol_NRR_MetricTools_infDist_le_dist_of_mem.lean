-- Prove2me | solution 1 for NRR.MetricTools.infDist_le_dist_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:03.230581+00:00
-- url     : https://prove2.me/submissions/107db608-e4e9-4fcc-a9fd-57d54c2c1b87

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    {S : Set Z} {z s : Z} (hs : s ∈ S) :
    Metric.infDist z S ≤ dist z s :=
  Metric.infDist_le_dist_of_mem hs
end NRR.MetricTools
