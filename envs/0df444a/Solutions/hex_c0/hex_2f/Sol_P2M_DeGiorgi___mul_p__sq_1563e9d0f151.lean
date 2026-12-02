-- Prove2me | solution 1 for P2M_DeGiorgi___mul_p__sq_1563e9d0f151
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:09.01427+00:00
-- url     : https://prove2.me/submissions/8b32e389-aa91-459a-8776-a6a3aa04eec6

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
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
    A.1.Λ * weakHarnackP0 A ^ 2 = c_crossover' d ^ 2 := by
  unfold weakHarnackP0
  have hΛ_pos := A.1.Λ_pos
  have hΛsqrt_pos : 0 < A.1.Λ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hΛ_pos _
  have hΛsqrt_sq : A.1.Λ ^ ((1 : ℝ) / 2) * A.1.Λ ^ ((1 : ℝ) / 2) = A.1.Λ := by
    rw [← Real.rpow_add hΛ_pos]; norm_num
  field_simp [ne_of_gt hΛsqrt_pos]
  nlinarith [hΛsqrt_sq]
end DeGiorgi
