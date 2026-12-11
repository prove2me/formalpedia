-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.geR_of_ceil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:14:23.192741+00:00
-- url     : https://prove2.me/submissions/b3a3ea04-029a-4940-9280-765290ffbe63

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
theorem solution {s t : ℝ} {v : WithTop ℤ} (h1 : s ≤ t) (h2 : ((⌈t⌉ : ℤ) : WithTop ℤ) ≤ v) : geR v s := by
  intro z hz
  rw [hz] at h2
  have := Int.cast_le (R:=ℝ) |>.mpr (WithTop.coe_le_coe.mp h2)
  exact h1.trans ((Int.le_ceil t).trans this)