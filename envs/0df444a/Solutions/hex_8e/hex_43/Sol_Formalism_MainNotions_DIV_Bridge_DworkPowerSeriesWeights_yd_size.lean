-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.yd_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:54:16.409246+00:00
-- url     : https://prove2.me/submissions/8ebe3a63-92d0-42b9-b09e-329e62034f68

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution (μ : YoungDiagram) : μ.cells.card = ∑ c : Fin (μ.rowLen 0), μ.colLen c := by
  have H : ∀ p ∈ μ.cells, p.2 ∈ Finset.range (μ.rowLen 0) := by
    intro p hp
    rw [Finset.mem_range]
    have h0 : (0, p.2) ∈ μ := μ.up_left_mem (Nat.zero_le p.1) le_rfl ((YoungDiagram.mem_cells p).1 hp)
    exact YoungDiagram.mem_iff_lt_rowLen.1 h0
  rw [Finset.card_eq_sum_card_fiberwise H, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [YoungDiagram.colLen_eq_card]
  rfl
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
