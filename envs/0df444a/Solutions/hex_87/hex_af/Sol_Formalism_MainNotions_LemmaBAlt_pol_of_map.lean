-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.pol_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:20.446132+00:00
-- url     : https://prove2.me/submissions/6f7b692c-46fb-46ca-b9c6-f4973dd0cd51

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (O : Type*) [CommRing O] [IsDomain O] {σ : Type*}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] {ι : Type*} {n : ℕ} (d : ι → ℕ)
    (f : MvPolynomial (ι × Fin n) O) (h : MvPolynomial.map (algebraMap O (KK O)) f ∈ Pol (KK O) n d) :
    f ∈ Pol O n d := by
  unfold Pol at h ⊢
  rw [MvPolynomial.mem_restrictSupport_iff] at h ⊢
  rwa [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective O (KK O))] at h
end Formalism.MainNotions.LemmaBAlt
