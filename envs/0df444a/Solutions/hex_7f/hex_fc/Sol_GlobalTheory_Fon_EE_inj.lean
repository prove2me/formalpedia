-- Prove2me | solution 1 for GlobalTheory.Fon.EE_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:23.79938+00:00
-- url     : https://prove2.me/submissions/70590417-4a99-4aba-b5e3-b94c3ec38a03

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
namespace GlobalTheory.Fon
theorem _root_.solution [IsHausdorff (Ideal.span {(l : O)}) O] :
    Function.Injective (algebraMap (LetA O n) (EE l O n)) :=
  fun _ _ h => funext fun i => ιE_injective (l := l) (congrFun h i)
end GlobalTheory.Fon
