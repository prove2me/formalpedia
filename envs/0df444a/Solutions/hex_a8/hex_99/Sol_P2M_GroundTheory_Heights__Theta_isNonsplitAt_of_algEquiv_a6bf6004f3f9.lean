-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:18:53.597284+00:00
-- url     : https://prove2.me/submissions/07abb521-16e1-446c-b160-e3938fa1f28d

import Mathlib
import Definitions.hex_2b.hex_86.Def_GroundTheory_HeightsAndTheta_Theta_RealSignature
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Matrix GroundTheory.Automorphic NumberField NumberField.InfinitePlace.Completion TensorProduct
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {w : InfinitePlace K} (hw : w.IsReal)
omit [Algebra.IsQuadraticExtension K E]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {d : K} (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0)
    (hd : ringEquivRealOfIsReal hw (algebraMap K w.Completion d) < 0) : IsNonsplitAt E w :=
  MulEquiv.isField (MulEquiv.isField (Field.toIsField ℂ) (quadComplexEquiv _ hd).toMulEquiv)
    (tensorQuadEquiv ψ w.Completion).toMulEquiv
end GroundTheory.Heights₂.Theta
