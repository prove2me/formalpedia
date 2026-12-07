-- Prove2me | solution 2 for Formalism.DworkPowerSeriesWeights.asmOne_lin_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:21:16.420384+00:00
-- url     : https://prove2.me/submissions/8a955acf-6424-48ec-ade8-e93797d11170

import Definitions.hex_ed.hex_05.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmRDotAddRight
import Definitions.hex_21.hex_eb.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmOne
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
universe u v
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
theorem solution {K : Type u} [NormedField K] {ι : Type v} [Fintype ι] (c : ι → K) :
    MvPowerSeries.constantCoeff (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.X i) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
