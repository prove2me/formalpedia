-- Prove2me | solution 1 for GroundTheory.Automorphic.IsSubquotient.jacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:30:56.153136+00:00
-- url     : https://prove2.me/submissions/038626b2-e541-475c-b2c0-714129181c83

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_a0.hex_ae.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_surjective
import Theorems.hex_71.hex_b5.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_injective
import Theorems.hex_3a.hex_df.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective_of_surjective
import Theorems.hex_6a.hex_2b.Thm_GroundTheory_Automorphic_isSmooth_subrep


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
namespace _root_.GroundTheory.Automorphic.IsSubquotient
theorem _root_.solution (hX : IsSmooth X) (h : IsSubquotient π X) (γ : Fin n → ℕ) :
    IsSubquotient (jacquetRep F n γ π) (jacquetRep F n γ X) := by
  obtain ⟨C, p, hp⟩ := h
  exact .of_injective_of_surjective (jacquetMap F n γ (subrepInclusion C))
    (jacquetMap_injective (isSmooth_subrep hX C) hX _ (fun a b h => Subtype.ext h) γ)
    (jacquetMap F n γ p) (jacquetMap_surjective p hp γ)
end _root_.GroundTheory.Automorphic.IsSubquotient
end GroundTheory.Automorphic.Parabolic
