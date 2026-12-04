-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.cc_resV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:39:15.315487+00:00
-- url     : https://prove2.me/submissions/825dc3f5-9274-4e42-8acf-68baf95cf1da

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_15.hex_21.Thm_Formalism_L2_KerInert_Loc_resV_coeff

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
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution (f : κ → ι) (a : MvPowerSeries ι R) :
    MvPowerSeries.constantCoeff (resV f a) = MvPowerSeries.constantCoeff a := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    resV_coeff, Finsupp.mapDomain_zero]
end Formalism.L2.KerInert.Loc
