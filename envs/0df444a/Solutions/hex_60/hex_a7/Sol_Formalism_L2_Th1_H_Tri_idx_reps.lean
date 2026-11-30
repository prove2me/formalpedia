-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.idx_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:14:55.019163+00:00
-- url     : https://prove2.me/submissions/81b4bb0a-ea32-4ecf-a7d4-8b163efa024b

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Theorems.hex_81.hex_7a.Thm_Formalism_L2_Th1_H_Tri_idx_inj
import Theorems.hex_12.hex_66.Thm_Formalism_L2_Th1_H_Tri_idx_pairs
import Theorems.hex_bc.hex_36.Thm_Formalism_L2_Th1_H_Tri_idx_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.Tri
theorem _root_.solution {Λ₁ Λ₂ Λ₃ : AddSubgroup V} {S₂ S₃ : Finset V} (hS₂ : IsReps Λ₁ Λ₂ S₂)
    (hS₃ : IsReps Λ₂ Λ₃ S₃) : IsReps (triv Λ₁ Λ₂ Λ₃) (pairs Λ₁ Λ₂ Λ₃) (idx Λ₁ S₂ S₃) := by
  refine ⟨fun p hp => idx_pairs hS₂ hS₃ hp, fun p hp q hq h => idx_inj hS₂ hS₃ hp hq h, fun p hp => ?_⟩
  obtain ⟨q, hq, h⟩ := idx_surj hS₂ hS₃ hp
  refine ⟨q, hq, ?_⟩
  have := (triv Λ₁ Λ₂ Λ₃).neg_mem h
  rwa [neg_sub] at this
end Formalism.L2.Th1.H.Tri
