-- Prove2me | solution 3 for Formalism.ELL.FormalGroupCubeJets.FK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:50.123545+00:00
-- url     : https://prove2.me/submissions/5737205a-363d-474a-bf18-423c48b21293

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toPowerSeries; try unfold MvPowerSeries.map; try unfold unitBall; first | rfl | ring | abel | norm_num | simp_all | grind)
