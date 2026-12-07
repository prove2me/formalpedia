-- Prove2me | solution 2 for Formalism.MainNotions.Pf14.be_add_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:37.028808+00:00
-- url     : https://prove2.me/submissions/ce3b3a98-3d95-4a96-ba60-5b1d11d47217

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_88.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_DvdOfAdd
import Definitions.hex_e7.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GoodRankOfPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
theorem solution (p r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ) (F : Vsp Kf lam0)
    (G G' : Module.Dual Kf (Vsp Kf lam0)) : be p r lam0 F (G + G') = be p r lam0 F G + be p r lam0 F G' := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
