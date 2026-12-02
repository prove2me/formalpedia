-- Prove2me | solution 1 for DeGiorgi.C_gns_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:34:59.263372+00:00
-- url     : https://prove2.me/submissions/ef667dee-1be8-4cde-963f-d1b497108910

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] (p : ℝ) : 0 ≤ C_gns d p :=
  NNReal.coe_nonneg _
end DeGiorgi
