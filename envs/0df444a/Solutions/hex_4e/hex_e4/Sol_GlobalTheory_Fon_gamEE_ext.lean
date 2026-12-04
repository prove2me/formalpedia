-- Prove2me | solution 1 for GlobalTheory.Fon.gamEE_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:49.201502+00:00
-- url     : https://prove2.me/submissions/2255c3ec-e3e1-470d-8d9f-0048049a7cc8

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient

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
variable (l : ℕ) (O : Type) [CommRing O] (n : ℕ)
variable [Fact l.Prime]
variable {l} [Algebra ℤ_[l] O]
namespace GlobalTheory.Fon
theorem _root_.solution (c : ℤ_[l]ˣ) (a : LetA O n) : gamEE O n c (algebraMap (LetA O n) _ a) =
    algebraMap (LetA O n) _ (gamA O n (c : ℤ_[l]) a) := funext fun _ => completedLocalizedGammaAction_comp _ _
end GlobalTheory.Fon
