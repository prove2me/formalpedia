-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.isHaarOn_fourier_of_isHaarOn_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:52.164598+00:00
-- url     : https://prove2.me/submissions/f2e31e93-505e-4f26-8b04-38c9fd426111

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Theorems.hex_5b.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_haarUp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hSF : HaarUniqueSF) (hCW : ClosedW) (hHW : HaarWExists) {k r : ℕ}
    {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hμ : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) : Formalism.FourierDecayAlt.B.IsHaarOn (UWset k r z) μW := by
  obtain ⟨μ₀, h₀⟩ := hHW k r z hz hT
  exact haarUp hSF (hCW k r z) h₀ hμ
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
