-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.QB.psiB_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:26:50.874652+00:00
-- url     : https://prove2.me/submissions/aa2bddc3-b079-46dd-8f82-60ab801cd79c

import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K B σ : Type} [Field K] [CommRing B] [Algebra K B]
namespace Formalism.MainNotions.flipOneThree.Pf.QB
theorem _root_.solution (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (w : σ) :
    psiB B ψ (X w) = map (algebraMap K B) (ψ (X w)) := by
  show eval₂ _ _ (X w) = _
  rw [eval₂_X]
end Formalism.MainNotions.flipOneThree.Pf.QB
