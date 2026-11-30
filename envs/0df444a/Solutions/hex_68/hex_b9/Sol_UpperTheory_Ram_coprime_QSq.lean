-- Prove2me | solution 1 for UpperTheory.Ram.coprime_QSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:52:29.7281+00:00
-- url     : https://prove2.me/submissions/bee8cda6-93c3-495f-9d62-be8037be6a21

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Theorems.hex_c6.hex_e8.Thm_Formalism_HC_HostRaw_dvd_QSq_iff
import Theorems.hex_09.hex_f0.Thm_UpperTheory_Small_not_dvd_QS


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
theorem _root_.solution {l : ℕ} (hl : l.Prime) (hs : l ∉ H.small) (hq : l ≠ H.q) : Nat.Coprime (H.QS * H.q) l := by
  refine ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_).symm
  rcases (H.toHostRaw.dvd_QSq_iff hl).1 h with h | h
  · exact UpperTheory.Small.not_dvd_QS H hl hs h
  · exact hq h
end UpperTheory.Ram
