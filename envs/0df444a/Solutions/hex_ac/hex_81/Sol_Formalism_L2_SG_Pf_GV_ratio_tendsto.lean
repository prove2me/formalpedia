-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.ratio_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:07.09319+00:00
-- url     : https://prove2.me/submissions/6f6e8887-765f-4a97-90d8-73615b396089

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_3d.hex_a6.Thm_Formalism_L2_SG_Pf_GV_ratio_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_7b.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_volU_pos__f5a26345d983


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution (k : ℕ) :
    Tendsto (Gauge.ratioAt (εT k)) (𝓝[>] (0 : ℝ))
      (𝓝 ((Formalism.REAL.muG (εT k) Set.univ).toReal / (ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k)))) := by
  set Z := (Formalism.REAL.muG (εT k) Set.univ).toReal with hZ
  set D := ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k) with hD
  have hDp : 0 < D := mul_pos (ReciprocityTheory.ChartRestriction.DS.volU_pos' k) (by positivity)
  have hZp : 0 < Z := by
    have h0 : Formalism.REAL.muG (εT k) Set.univ ≠ 0 := (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
    exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
  set c := Z / D with hc
  have hcp : 0 < c := div_pos hZp hDp
  rw [tendsto_order]
  constructor
  · intro a ha
    set η := min (1 / 2) ((c - a) / (2 * c)) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hηa : η ≤ (c - a) / (2 * c) := min_le_right _ _
    obtain ⟨δ, hδ, hb⟩ := ratio_bounds (k := k) hη0
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨hρ0, hρδ⟩
    have h1 := (hb ρ hρ0 hρδ).1
    have : a < Z * (1 - η) / D := by
      have e : Z * (1 - η) / D = c * (1 - η) := by rw [hc]; ring
      rw [e]
      have : c * η ≤ (c - a) / 2 := by
        have := mul_le_mul_of_nonneg_left hηa hcp.le
        have e2 : c * ((c - a) / (2 * c)) = (c - a) / 2 := by field_simp
        linarith
      nlinarith
    linarith
  · intro b hb
    set η := (b - c) / (2 * c) with hη
    have hη0 : 0 < η := div_pos (by linarith) (by positivity)
    obtain ⟨δ, hδ, hbd⟩ := ratio_bounds (k := k) hη0
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨hρ0, hρδ⟩
    have h1 := (hbd ρ hρ0 hρδ).2
    have : Z * (1 + η) / D < b := by
      have e1 : Z * (1 + η) / D = c * (1 + η) := by rw [hc]; ring
      have e2 : c * (1 + η) = c + (b - c) / 2 := by rw [hη]; field_simp
      rw [e1, e2]; linarith
    linarith
end Formalism.L2.SG.Pf.GV
