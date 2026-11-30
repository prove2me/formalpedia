-- Prove2me | solution 1 for UpperTheory.V.CA.IsCplAt.self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:54.306042+00:00
-- url     : https://prove2.me/submissions/0448069d-5f8b-4b5c-97f5-870cac6cf0a6

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.CA
namespace UpperTheory.V.CA
namespace IsCplAt
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] : IsCplAt (maximalIdeal R) R where
  noeth := inferInstance
  complete := inferInstance
  comap_pow n := Ideal.comap_id _
  dense n r := ⟨r, by simp⟩
end IsCplAt
end UpperTheory.V.CA
