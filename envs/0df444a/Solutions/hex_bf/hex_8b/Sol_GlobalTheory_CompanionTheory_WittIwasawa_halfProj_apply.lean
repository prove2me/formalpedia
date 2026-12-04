-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WittIwasawa.halfProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:05:30.645485+00:00
-- url     : https://prove2.me/submissions/56cbc507-5408-4fb2-bad2-0d83f6e41673

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WittIwasawa
theorem _root_.solution (T : V →ₗ[ℂ] V) (s : ℂ) (x : V) :
    halfProj T s x = (1 / 2 : ℂ) • (x + s • T x) := rfl
end GlobalTheory.CompanionTheory.WittIwasawa
