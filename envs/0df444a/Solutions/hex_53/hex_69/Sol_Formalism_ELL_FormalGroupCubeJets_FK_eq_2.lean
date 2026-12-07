-- Prove2me | solution 2 for Formalism.ELL.FormalGroupCubeJets.FK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:29.904662+00:00
-- url     : https://prove2.me/submissions/7f4acd57-bcec-41e1-bdd1-e4337ee37595

import Mathlib
import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_29.hex_15.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupCubeJets
open MvPowerSeries Formalism.G Formalism.G.LogCR Formalism.G.LogP
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable (F : FormalGroup (unitBall K))
theorem solution : (FK F).toPowerSeries = MvPowerSeries.map (unitBall K).subtype F.toPowerSeries := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
