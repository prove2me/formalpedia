-- Prove2me | solution 1 for UpperTheory.V.Ws.Asm.linked_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:47:53.736308+00:00
-- url     : https://prove2.me/submissions/9d53929d-c4db-4954-a80c-05276de823a2

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
import Theorems.hex_8f.hex_94.Thm_UpperTheory_V_Ws_Asm_isRes_map
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_c1.hex_cc.Thm_UpperTheory_V_Ws_PD_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution [TopologicalSpace Γ] (h : Φ.IsRes a P) : Φ.Linked a P P := by
  have e : ∀ t : R, (P.map C).map (evalRingHom t) = P := fun t => by
    have : (evalRingHom t).comp C = RingHom.id R := by ext; simp
    rw [PD.map_map, this]; rfl
  exact ⟨P.map C, isRes_map h C, e 0, e 1⟩
end UpperTheory.V.Ws.Asm
