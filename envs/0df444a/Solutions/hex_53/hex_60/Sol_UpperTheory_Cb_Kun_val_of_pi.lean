-- Prove2me | solution 1 for UpperTheory.Cb.Kun.val_of_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:04.7789+00:00
-- url     : https://prove2.me/submissions/5c927cde-c014-401b-9707-b3808d061c41

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition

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
theorem _root_.solution [Fintype ι] {F : Finset ι → Submodule k E} (hF : ∀ s t, s.Nonempty → s ⊆ t → F s ≤ F t) {p : ℕ}
    {a : coch F} (h : (grC F hF).π p a = a) {s : Finset ι} (hs : s.card ≠ p) : a.1 s = 0 := by
  rw [← h]
  show prL k ι E p a.1 s = 0
  rw [prL_apply, if_neg hs]
end UpperTheory.Cb.Kun
