-- Prove2me | solution 1 for GlobalTheory.Fon.Xs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:43:03.517204+00:00
-- url     : https://prove2.me/submissions/6ad834b7-a4cf-4c96-b600-6fd4328d2456

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Theorems.hex_2c.hex_7b.Thm_GlobalTheory_Fon_cyclotomicFrobeniusPowerSeries_pow_apply_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ) (R : Type) [CommRing R]
namespace GlobalTheory.Fon
theorem _root_.solution (s : ℕ) : Xs l R s = (phi0 l R ^ (s - 1)) X := (cyclotomicFrobeniusPowerSeries_pow_apply_X l R _).symm
end GlobalTheory.Fon
