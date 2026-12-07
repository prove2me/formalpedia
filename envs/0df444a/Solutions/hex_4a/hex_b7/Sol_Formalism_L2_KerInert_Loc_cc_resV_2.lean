-- Prove2me | solution 2 for Formalism.L2.KerInert.Loc.cc_resV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:37:04.466414+00:00
-- url     : https://prove2.me/submissions/18a00af1-cdba-4573-b2cb-c18af12e5aa9

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_84.hex_3a.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_resV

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
theorem solution (f : κ → ι) (a : MvPowerSeries ι R) :
    MvPowerSeries.constantCoeff (resV f a) = MvPowerSeries.constantCoeff a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
