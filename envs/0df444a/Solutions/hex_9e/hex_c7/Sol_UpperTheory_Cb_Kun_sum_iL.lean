-- Prove2me | solution 1 for UpperTheory.Cb.Kun.sum_iL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:59.025282+00:00
-- url     : https://prove2.me/submissions/c02ac776-778a-414c-8d87-0f6b85eba247

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_c6.hex_c9.Thm_UpperTheory_Cb_Kun_rL_val
import Theorems.hex_be.hex_36.Thm_UpperTheory_Cb_Kun_iL_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution [Fintype ι] (F : Finset ι → Submodule k E) (a : coch F) : ∑ I, iL F I (rL F I a) = a := by
  refine Subtype.ext (funext fun s => ?_)
  rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [iL_val]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [(mem_coch.1 a.2).1]
    · simp [hs, rL_val]
  · intro b _ hb
    rw [iL_val, if_neg]
    exact fun h => hb h.2.symm
  · simp
end UpperTheory.Cb.Kun
