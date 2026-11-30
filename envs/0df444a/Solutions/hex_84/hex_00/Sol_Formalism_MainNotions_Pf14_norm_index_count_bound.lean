-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.norm_index_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:38.067275+00:00
-- url     : https://prove2.me/submissions/1c992df9-6c77-477e-9981-b9d0bf89be97

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (A A' x u dV Pi q : ℝ) (nb n2 : ℕ) (hA : A ≤ A') (hx : 0 ≤ x) (hu : 0 ≤ u) (hdV : 0 ≤ dV)
    (hPi : 0 ≤ Pi) (hq : 0 < q) (h1 : q⁻¹ * ((1 - A * x) * Pi) ≤ nb) (h2 : u * dV ≤ Pi * n2) :
    (1 - A' * x) * u * dV / q ≤ ((nb * n2 : ℕ) : ℝ) := by
  push_cast
  have hq' : 0 < q⁻¹ := inv_pos.mpr hq
  rcases le_or_gt 0 (1 - A' * x) with hB | hB
  · have e1 : 1 - A' * x ≤ 1 - A * x := by nlinarith
    have s1 : (1 - A' * x) * u * dV ≤ (1 - A' * x) * (Pi * n2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hB
    have s2 : (1 - A' * x) * (Pi * n2) ≤ (1 - A * x) * (Pi * n2) :=
      mul_le_mul_of_nonneg_right e1 (by positivity)
    have s3 : q⁻¹ * ((1 - A * x) * Pi) * n2 ≤ nb * n2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [div_eq_mul_inv]
    calc (1 - A' * x) * u * dV * q⁻¹ ≤ (1 - A * x) * (Pi * n2) * q⁻¹ :=
          mul_le_mul_of_nonneg_right (s1.trans s2) hq'.le
      _ = q⁻¹ * ((1 - A * x) * Pi) * n2 := by ring
      _ ≤ nb * n2 := s3
  · have hn : (1 - A' * x) * u * dV ≤ 0 := by
      have := mul_nonneg hu hdV
      nlinarith
    exact (div_nonpos_of_nonpos_of_nonneg hn hq.le).trans (by positivity)
end Formalism.MainNotions.Pf14
