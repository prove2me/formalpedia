-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.jacquetMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:21.576775+00:00
-- url     : https://prove2.me/submissions/084ac886-4d10-451a-9c4f-6c9793f5e034

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_9f.hex_41.Thm_GroundTheory_Automorphic_Parabolic_exact_jacquetMap
import Theorems.hex_71.hex_17.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {X : Representation ℂ (GL (Fin n) F) V} {π : Representation ℂ (GL (Fin n) F) V'}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hX : IsSmooth X) (hπ : IsSmooth π)
    (i : Representation.IntertwiningMap X π) (hi : Injective i) (γ : Fin n → ℕ) :
    Injective (jacquetMap F n γ i) := by
  have hex := exact_jacquetMap (β := γ) hX hπ (0 : Representation.IntertwiningMap X X) i
    (fun y => ⟨fun hy => ⟨0, by
      show (0 : V) = y
      exact (hi (hy.trans (map_zero i).symm)).symm⟩, by rintro ⟨z, rfl⟩; exact map_zero i⟩)
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨z, hz⟩ := (hex y).1 hy
  obtain ⟨z, rfl⟩ := Representation.Coinvariants.mk_surjective _ z
  rw [jacquetMap_mk] at hz
  rw [← hz]
  exact map_zero (Representation.Coinvariants.mk _)
end GroundTheory.Automorphic.Parabolic
