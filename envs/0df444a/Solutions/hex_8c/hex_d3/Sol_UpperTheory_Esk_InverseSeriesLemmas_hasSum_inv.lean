-- Prove2me | solution 1 for UpperTheory.Esk.InverseSeriesLemmas.hasSum_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:15:28.2385+00:00
-- url     : https://prove2.me/submissions/08e2858b-f2b8-4473-9859-d69357ed4810

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_f4.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_InverseSeriesSummable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.InverseSeriesLemmas
namespace UpperTheory.Esk.InverseSeriesLemmas
theorem _root_.solution {G Y : Type} [Group G] [MeasurableSpace Y] [MulAction G Y] (b : Y → ℝ)
    (hb : IsCut G b) (y : Y) : HasSum (fun g : G => b (g⁻¹ • y)) 1 := by
  have h := (Equiv.inv G).hasSum_iff.mpr (hb.sum y)
  exact h
end UpperTheory.Esk.InverseSeriesLemmas
