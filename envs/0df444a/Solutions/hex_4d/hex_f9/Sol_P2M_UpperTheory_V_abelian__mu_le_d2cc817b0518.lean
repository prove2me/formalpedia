-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__mu_le_d2cc817b0518
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:14:55.654185+00:00
-- url     : https://prove2.me/submissions/0eaefa0b-25c6-41f0-a1dd-39153a3fdbd6

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.abelian₂
theorem _root_.solution (f : O⟦X⟧) (n : ℕ) : mu f ≤ IsDiscreteValuationRing.addVal O (coeff n f) := iInf_le _ n
end UpperTheory.V.abelian₂
