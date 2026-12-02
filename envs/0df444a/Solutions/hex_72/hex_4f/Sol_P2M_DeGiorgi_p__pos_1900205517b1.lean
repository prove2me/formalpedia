-- Prove2me | solution 1 for P2M_DeGiorgi_p__pos_1900205517b1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:25.293159+00:00
-- url     : https://prove2.me/submissions/6c0b7c35-3d10-4994-8261-705819d9f245

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
import Theorems.hex_9d.hex_82.Thm_P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    0 < weakHarnackP0 A := by
  unfold weakHarnackP0
  exact div_pos c_crossover'_pos (Real.rpow_pos_of_pos A.1.Λ_pos _)
end DeGiorgi
