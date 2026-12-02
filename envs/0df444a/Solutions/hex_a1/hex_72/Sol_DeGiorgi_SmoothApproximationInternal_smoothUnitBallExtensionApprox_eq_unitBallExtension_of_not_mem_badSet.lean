-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:18.226792+00:00
-- url     : https://prove2.me/submissions/7183bc00-7ad1-4d4c-8aac-bc61ce447371

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_cc.hex_4a.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_norm_ge
import Theorems.hex_a9.hex_e1.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore
import Theorems.hex_e5.hex_c7.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_shellCore_closed


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} {n : ℕ} {x : E}
    (hx : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n)) :
    smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x =
      unitBallExtension (d := d) ψ x := by
  let ε := unitBallApproxEps n
  have hε : 0 < unitBallApproxEps n := unitBallApproxEps_pos n
  have hx1 : x ∉ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) := by
    intro hx1
    exact hx (Or.inl hx1)
  have hx2 : x ∉ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n) := by
    intro hx2
    exact hx (Or.inr hx2)
  by_cases hinner : ‖x‖ ≤ 1 - ε
  · exact smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore (d := d) hε hinner
  · by_cases hshell : 1 + ε ≤ ‖x‖ ∧ ‖x‖ ≤ 2 - ε
    · exact smoothUnitBallExtensionApprox_eq_of_shellCore_closed (d := d) hε hshell.1 hshell.2
    · have hnotInner : 1 - ε < ‖x‖ := lt_of_not_ge hinner
      have hnorm_ge : 2 + ε ≤ ‖x‖ := by
        by_contra hfar
        have hfar' : ‖x‖ < 2 + ε := by linarith
        by_cases hlt : ‖x‖ < 1 + ε
        · exact hx1 ⟨hnotInner, hlt⟩
        · have hge : 1 + ε ≤ ‖x‖ := le_of_not_gt hlt
          by_cases hmid : ‖x‖ ≤ 2 - ε
          · exact hshell ⟨hge, hmid⟩
          · exact hx2 ⟨lt_of_not_ge hmid, hfar'⟩
      exact smoothUnitBallExtensionApprox_eq_of_norm_ge (d := d) hε hnorm_ge
end DeGiorgi.SmoothApproximationInternal
