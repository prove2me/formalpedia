-- Prove2me | solution 1 for UpperTheory.Ram.not_dvd_natAbs_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:37:16.075985+00:00
-- url     : https://prove2.me/submissions/d76b2070-1ee6-4f6f-85aa-bf1065a2755d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Theorems.hex_f4.hex_e4.Thm_Formalism_BasicNotions_Host_dvd_natAbs_discr_iff
import Theorems.hex_c5.hex_9f.Thm_UpperTheory_Small_not_dvd_condN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.BasicNotions
open scoped Pointwise
open UpperTheory UpperTheory.Ram
variable {R : Ranks} (H : Host R)
namespace UpperTheory.Ram
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hs : p ∉ H.small) (hq : p ≠ H.q) (hd : p ≠ H.d) :
    ¬ p ∣ (discr H.E).natAbs :=
  fun h => UpperTheory.Small.not_dvd_condN H hp hs hq hd ((H.dvd_natAbs_discr_iff hp).1 h)
end UpperTheory.Ram
