-- Prove2me | solution 1 for UpperTheory.V.Ws.Asm.linked_isRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:12.453773+00:00
-- url     : https://prove2.me/submissions/5821fb4e-566b-4f63-847e-e9612fab179f

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
import Theorems.hex_8f.hex_94.Thm_UpperTheory_V_Ws_Asm_isRes_map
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
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution [TopologicalSpace Γ] {P' : PD Φ.ι Γ R} (h : Φ.Linked a P P') : Φ.IsRes a P' := by
  obtain ⟨Q, hQ, -, rfl⟩ := h
  have k := isRes_map hQ (evalRingHom 1)
  have : (evalRingHom (1 : R)).comp (C.comp a) = a := by ext; simp
  rwa [this] at k
end UpperTheory.V.Ws.Asm
