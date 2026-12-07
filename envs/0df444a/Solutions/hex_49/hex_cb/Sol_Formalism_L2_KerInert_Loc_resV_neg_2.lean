-- Prove2me | solution 2 for Formalism.L2.KerInert.Loc.resV_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:15:42.824529+00:00
-- url     : https://prove2.me/submissions/1bfd5ebd-5abe-4e88-83d3-a16e35601a11

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
theorem solution (f : κ → ι) (a : MvPowerSeries ι R) : resV f (-a) = -resV f a := by 
  first | rfl | exact map_neg _ _
