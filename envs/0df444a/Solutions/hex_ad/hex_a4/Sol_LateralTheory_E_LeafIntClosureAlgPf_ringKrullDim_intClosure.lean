-- Prove2me | solution 1 for LateralTheory.E.LeafIntClosureAlgPf.ringKrullDim_intClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:33.122484+00:00
-- url     : https://prove2.me/submissions/9bc21d1d-323c-4b8a-9e4b-8c4c021404d7

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_CA_ringKrullDim_eq_of_isIntegral_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
namespace LateralTheory.E.LeafIntClosureAlgPf
theorem _root_.solution (u : L) (hu : Transcendental Ω u) :
    ringKrullDim (integralClosure (Algebra.adjoin Ω {u}) L) = 1 := by
  have h1 := ReciprocityTheory.CA.ringKrullDim_eq_of_isIntegral_of_injective (A := Algebra.adjoin Ω {u})
    (B := integralClosure (Algebra.adjoin Ω {u}) L) (fun a b h => Subtype.ext (congrArg (Subtype.val : integralClosure (Algebra.adjoin Ω {u}) L → L) h))
  have h2 := ringKrullDim_eq_of_ringEquiv (Polynomial.algEquivOfTranscendental Ω u hu).toRingEquiv
  rw [h1, ← h2]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField Ω)
end LateralTheory.E.LeafIntClosureAlgPf
