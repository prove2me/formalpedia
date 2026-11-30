-- Prove2me | solution 1 for UpperTheory.Ram.notMem_small_of_QS_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:37:40.501396+00:00
-- url     : https://prove2.me/submissions/1007c0cb-676c-4959-a835-aa8f9afa6d2a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Theorems.hex_14.hex_26.Thm_Formalism_HC_HostRaw_mem_small_iff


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
theorem _root_.solution {A : Type} [CommRing A] {Q : Ideal A} {l : ℕ} (hlQ : (l : A) ∈ Q)
    (h : ((H.QS : ℕ) : A) ∉ Q) : l ∉ H.small := by
  intro hs
  obtain ⟨c, hc⟩ := ((H.toHostRaw.mem_small_iff).1 hs).2
  exact h (by rw [hc]; push_cast; exact Q.mul_mem_right _ hlQ)
end UpperTheory.Ram
