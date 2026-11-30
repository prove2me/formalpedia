-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.om_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:39.23693+00:00
-- url     : https://prove2.me/submissions/8aa383dd-f8fd-452b-9579-5b972798b6d8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_55.hex_49.Thm_GlobalTheory_SplitWeil_Model_nabs_one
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
omit [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution {N M : ℕ} (μ : kˣ →* ℂˣ) (h : GL (Fin N) k)
    (hμ : μ (Matrix.GeneralLinearGroup.det h) = 1) (hn : nabs k (Matrix.GeneralLinearGroup.det h) = 1)
    (Φ : Matrix (Fin N) (Fin M) k → ℂ) (x : Matrix (Fin N) (Fin M) k) :
    om μ (1 : GL (Fin M) k) h Φ x = Φ ((h⁻¹ : GL (Fin N) k).val * x) := by
  simp [om, hμ, hn, GlobalTheory.SplitWeil.Model.nabs_one]
end PositivityTheory.Rg.Ming.GermX
