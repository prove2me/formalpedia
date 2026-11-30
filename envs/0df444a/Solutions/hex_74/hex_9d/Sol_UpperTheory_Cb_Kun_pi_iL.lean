-- Prove2me | solution 1 for UpperTheory.Cb.Kun.pi_iL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:25.178529+00:00
-- url     : https://prove2.me/submissions/5b5a03c3-3695-4242-b2ff-8e0dcdf151f2

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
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
theorem _root_.solution [Fintype ι] (F : Finset ι → Submodule k E) (hF : ∀ s t, s.Nonempty → s ⊆ t → F s ≤ F t) (I : Finset ι)
    (x : F I) : (grC F hF).π I.card (iL F I x) = iL F I x := by
  refine Subtype.ext (funext fun s => ?_)
  show prL k ι E I.card (iL F I x).1 s = _
  rw [prL_apply, iL_val]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (by rw [h2.2]) h1
  · rfl
end UpperTheory.Cb.Kun
