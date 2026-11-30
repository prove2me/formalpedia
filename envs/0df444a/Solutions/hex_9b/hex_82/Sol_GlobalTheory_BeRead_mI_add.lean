-- Prove2me | solution 1 for GlobalTheory.BeRead.mI_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:55.468568+00:00
-- url     : https://prove2.me/submissions/2a51c055-51cb-4fce-8904-d54ade3699f3

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_f2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusMapSubstPair
import Theorems.hex_39.hex_93.Thm_GlobalTheory_BeRead_hasSubst_lK
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_BeRead_inParam_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeRead
open MvPowerSeries
variable {p : ℕ} [hp : Fact p.Prime]
local notation "φ" => Formalism.L2.G.Pend.k0ToC p
namespace GlobalTheory.BeRead
theorem _root_.solution {ι : Type} [Finite ι] (f g : MvPowerSeries ι (FormalGroupSystem.K0 p)) : mI (f + g) = mI f + mI g := by
  unfold mI
  rw [inParam_eq, inParam_eq, inParam_eq, subst_add hasSubst_lK, map_add]
end GlobalTheory.BeRead
