-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:35:58.665953+00:00
-- url     : https://prove2.me/submissions/5692f488-c77c-4f91-9105-d1da9ee31b96

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_15.hex_21.Thm_Formalism_L2_KerInert_Loc_resV_coeff
import Theorems.hex_31.hex_7a.Thm_Formalism_L2_KerInert_Loc_degree_mapDomain
import Theorems.hex_18.hex_75.Thm_Formalism_L2_KerInert_Loc_resV_pow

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
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution {ι κ : Type} [Finite ι] {f : κ → ι} (hf : Function.Injective f) (g : MvPowerSeries ι (K0 p)) :
    resV f (expS p g) = expS p (resV f g) := by
  ext n
  rw [resV_coeff]
  show expS p g (n.mapDomain f) = expS p (resV f g) n
  rw [expS, expS, degree_mapDomain]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← resV_pow hf, resV_coeff]
end Formalism.L2.KerInert.Loc
