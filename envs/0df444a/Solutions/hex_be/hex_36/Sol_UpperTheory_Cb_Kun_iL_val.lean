-- Prove2me | solution 1 for UpperTheory.Cb.Kun.iL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:02.789742+00:00
-- url     : https://prove2.me/submissions/81745bd9-f0f1-4772-b4b2-f1ce88248d0b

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
open Classical
namespace UpperTheory.Cb.Kun
theorem _root_.solution (F : Finset ι → Submodule k E) (I : Finset ι) (x : F I) (s : Finset ι) :
    (iL F I x).1 s = if I.Nonempty ∧ s = I then x.1 else 0 := by
  by_cases h : I.Nonempty
  · by_cases h' : s = I
    · subst h'
      simp [iL, h]
    · simp [iL, h, h', Pi.single_apply]
  · simp [iL, h]
end UpperTheory.Cb.Kun
