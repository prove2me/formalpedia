-- Prove2me | solution 1 for UpperTheory.V.Ws.Lat.TConj.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:41.829787+00:00
-- url     : https://prove2.me/submissions/94fcde2f-8382-4b35-a77a-1c9b044420bd

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_ce.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_CompanionTheory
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
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Lat
variable {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {R : Type} [CommRing R] (a : O →+* R)
namespace UpperTheory.V.Ws.Lat
namespace TConj
theorem _root_.solution {ι Γ R K : Type} [Group Γ] [CommRing R] [CommRing K] (f : R →+* K) (P : PD ι Γ R) : TConj f 1 P P := by
  constructor <;> intro _ <;> ext i j <;> simp [tconj, wv]
end TConj
end UpperTheory.V.Ws.Lat
