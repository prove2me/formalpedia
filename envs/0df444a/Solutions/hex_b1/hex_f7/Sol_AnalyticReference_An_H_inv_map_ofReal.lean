-- Prove2me | solution 1 for AnalyticReference.An.H.inv_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:21.012662+00:00
-- url     : https://prove2.me/submissions/b3912cf0-feb2-4787-952c-e63ee41d4339

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
variable {n k r : ℕ}
namespace AnalyticReference.An.H
theorem _root_.solution {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y.PosDef) :
    Y⁻¹.map Complex.ofReal = (Y.map Complex.ofReal)⁻¹ := by
  symm
  refine inv_eq_left_inv ?_
  have h := Matrix.map_mul (L := Y⁻¹) (M := Y) (f := Complex.ofRealHom)
  rw [nonsing_inv_mul _ (IsUnit.mk0 _ hY.det_pos.ne'), Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h.symm
end AnalyticReference.An.H
