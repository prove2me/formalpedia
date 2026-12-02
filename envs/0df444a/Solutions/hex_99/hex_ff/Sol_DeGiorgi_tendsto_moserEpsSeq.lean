-- Prove2me | solution 1 for DeGiorgi.tendsto_moserEpsSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:03.10416+00:00
-- url     : https://prove2.me/submissions/9e29682b-3537-4ca6-92aa-f08fa2003d3e

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution :
    Tendsto moserEpsSeq atTop (nhds 0) := by
  unfold moserEpsSeq
  have hbase : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h :=
    ((tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0)).comp
      hbase)
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun n => by
    change ((((n + 1 : ℕ) : ℝ))⁻¹) = (((n : ℝ) + 1)⁻¹)
    norm_num [Nat.cast_add]
end DeGiorgi
