-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ValGroup.exists_log_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:49:41.627487+00:00
-- url     : https://prove2.me/submissions/db833e67-546e-4e91-a290-2f10d8da698e

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Theorems.hex_49.hex_8f.Thm_GlobalTheory_TrueGeo_ValGroup_exists_log
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ValGroup
namespace GlobalTheory.TrueGeo.ValGroup
theorem _root_.solution {K : Type} [Field K] (w : AbsoluteValue K ℝ) (x x' : K) :
    ∃ a : K, a ≠ 0 ∧ Real.log (w x') - Real.log (w x) = Real.log (w a) := by
  obtain ⟨a, ha, h⟩ := exists_log w x
  obtain ⟨b, hb, h'⟩ := exists_log w x'
  refine ⟨b / a, div_ne_zero hb ha, ?_⟩
  rw [h, h', map_div₀, Real.log_div (w.ne_zero hb) (w.ne_zero ha)]
end GlobalTheory.TrueGeo.ValGroup
