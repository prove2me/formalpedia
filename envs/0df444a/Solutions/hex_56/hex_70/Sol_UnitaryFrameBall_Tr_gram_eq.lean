-- Prove2me | solution 1 for UnitaryFrameBall.Tr.gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:08.280452+00:00
-- url     : https://prove2.me/submissions/ff2bfa9d-426f-46d0-9f8f-defe06450cd5

import Mathlib
import Definitions.hex_2b.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ZeroMemLieBall
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Tr
variable {ι : Type} {r : ℕ}
namespace UnitaryFrameBall.Tr
theorem _root_.solution [Fintype ι] {H : ι → Matrix (Fin r) (Fin r) ℂ} {n : ℕ} (b : Module.Basis (Fin n) ℝ (suLie H)) :
    (Matrix.of fun k l => trForm (b k).1 (b l).1) = LinearMap.BilinForm.toMatrix b (trB H) := by
  ext k l
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
end UnitaryFrameBall.Tr
