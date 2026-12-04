-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:33:24.984386+00:00
-- url     : https://prove2.me/submissions/edaf0016-06f0-4c54-8df3-36bb2c340ede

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
theorem _root_.solution [Finite ι] {f : κ → ι} (hf : Function.Injective f) (k : κ) :
    resV f (MvPowerSeries.X (f k) : MvPowerSeries ι R) = MvPowerSeries.X k := by
  classical
  ext n
  rw [resV_coeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases h : n = Finsupp.single k 1
  · rw [if_pos h, if_pos (by rw [h, Finsupp.mapDomain_single])]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    apply Finsupp.mapDomain_injective hf
    rw [h', Finsupp.mapDomain_single]
end Formalism.L2.KerInert.Loc
