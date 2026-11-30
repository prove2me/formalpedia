-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.cj_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:56.621835+00:00
-- url     : https://prove2.me/submissions/392d43f8-35c6-4643-a3b5-e72755f982ec

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (e : A ≃ₐ[ℚ] A')
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (g : A ⊗[ℚ] V ≃ₗ[A] A ⊗[ℚ] V) (x : A ⊗[ℚ] V) :
    cj e V g (tr e V x) = tr e V (g x) := by
  simp [cj]
end GlobalTheory.NormLevelCompare
