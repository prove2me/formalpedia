-- Prove2me | solution 1 for UpperTheory.Ram.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:15:52.266339+00:00
-- url     : https://prove2.me/submissions/c4568762-893e-49ec-8a2e-8d9623ba78bb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Theorems.hex_b1.hex_b1.Thm_UpperTheory_Ram_half_ne_bot
import Theorems.hex_22.hex_1b.Thm_UpperTheory_Ram_half_not_le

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
theorem _root_.solution (Q : Ideal (𝓞 H.E)) [Q.IsPrime] (h : ((H.QS * H.q : ℕ) : 𝓞 H.E) ∉ Q) :
    ∃ z : 𝓞 H.E, z ∉ Q ∧ ∀ t ∈ H.AA0, ∃ w : 𝓞 H.E, (w : H.E) = t * (z : H.E) := by
  obtain ⟨z, hz, hzP⟩ := Set.not_subset.1 (half_not_le H Q h)
  have hB : ((H.𝔟 : Ideal (𝓞 H.E)) : FractionalIdeal (nonZeroDivisors (𝓞 H.E)) H.E) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 (half_ne_bot H)
  refine ⟨z, hzP, fun t ha => ?_⟩
  unfold Host.AA0 at ha
  rw [FractionalIdeal.mem_inv_iff hB] at ha
  obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).1 (ha _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨z, hz, rfl⟩))
  exact ⟨w, hw⟩
end UpperTheory.Ram
