-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.hkT_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:14.635392+00:00
-- url     : https://prove2.me/submissions/fc878ebe-d24b-42e4-9239-697c73befe7a

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_HeightCounting_FormsStep_hLr_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
variable (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw)
namespace GlobalTheory.HeightCounting.FormsStep
theorem _root_.solution (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool) (P : PlE D.host) : hkT D T S In i j b 0 P = 1 := by
  unfold hkT
  rw [hLr_zero, map_one, pow_zero, one_smul]
  rfl
end GlobalTheory.HeightCounting.FormsStep
