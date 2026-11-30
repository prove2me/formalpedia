-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.nabs_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:36.430819+00:00
-- url     : https://prove2.me/submissions/00c101fa-f247-4925-8d60-aa50cee90bc6

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_55.hex_49.Thm_GlobalTheory_SplitWeil_Model_nabs_one
import Theorems.hex_20.hex_a6.Thm_GlobalTheory_SplitWeil_nabs_le_of_valuation_le
import Theorems.hex_84.hex_db.Thm_GlobalTheory_SplitWeil_nabs_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution {u : kˣ} (hu : valuation k (u : k) = 1) : nabs k u = 1 := by
  have hinv : valuation k ((u⁻¹ : kˣ) : k) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  apply le_antisymm
  · have := GlobalTheory.SplitWeil.nabs_le_of_valuation_le (k := k) (x := u) (y := 1) (by simp [hu])
    simpa [GlobalTheory.SplitWeil.nabs_one] using this
  · have := GlobalTheory.SplitWeil.nabs_le_of_valuation_le (k := k) (x := 1) (y := u) (by simp [hu])
    simpa [GlobalTheory.SplitWeil.nabs_one] using this
end PositivityTheory.Rg.Ming.GermX
