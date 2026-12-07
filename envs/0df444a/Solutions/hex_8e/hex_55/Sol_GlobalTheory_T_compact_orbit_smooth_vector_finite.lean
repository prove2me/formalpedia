-- Prove2me | solution 1 for GlobalTheory.T.compact_orbit_smooth_vector_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:11.718344+00:00
-- url     : https://prove2.me/submissions/5e0cf3d3-0315-44ac-ab60-c30b8ef0ebe1

import Mathlib
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFinite
import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_0b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFiniteStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c2.hex_8c.Thm_GlobalTheory_finite_orbit_of_fixed_near_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V]
    [Module ℂ V] (ρ : H →* Module.End ℂ V) (K : Subgroup H) (hK : IsCompact (K : Set H)) (x : V)
    (hx : ∃ U ∈ 𝓝 (1 : H), ∀ h ∈ U, h ∈ K → ρ h x = x), {y | ∃ k ∈ K, ρ k x = y}.Finite := by
  first | exact @GlobalTheory.finite_orbit_of_fixed_near_one | exact GlobalTheory.finite_orbit_of_fixed_near_one | (intros; apply GlobalTheory.finite_orbit_of_fixed_near_one <;> assumption)
end _root_.GlobalTheory.T
