-- Prove2me | solution 1 for UpperTheory.InertGen.ordCompl_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:06.730722+00:00
-- url     : https://prove2.me/submissions/c956bb7d-274b-4f26-9c96-e2e1583ce5fc

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_f2.hex_db.Thm_Formalism_HC_HostRaw_d_not_dvd_QSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)
namespace UpperTheory.InertGen
theorem _root_.solution : ordCompl[H.d] H.condN = H.QS * H.q := by
  have hN : H.condN = H.d ^ 1 * (H.QS * H.q) := by unfold HostRaw.condN; ring
  rw [hN]
  exact Nat.ordCompl_pow_mul_of_not_dvd 1 H.d_prime H.d_not_dvd_QSq
end UpperTheory.InertGen
