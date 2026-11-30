-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.big_le_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:50.171129+00:00
-- url     : https://prove2.me/submissions/5797307f-73f9-424f-ae72-29890522e154

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Theorems.hex_25.hex_55.Thm_Formalism_L2_Th1_H_Tri_mem_big
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.Tri
theorem _root_.solution (Λ₁ Λ₂ Λ₃ : AddSubgroup V) : big Λ₁ Λ₂ Λ₃ ≤ pairs Λ₁ Λ₂ Λ₃ := by
  intro p hp
  obtain ⟨t, ht, h1, h2⟩ := mem_big.1 hp
  refine ⟨?_, ?_, ?_⟩
  · have := Λ₃.add_mem h1.2 ht.2
    simpa using this
  · have := Λ₂.sub_mem h2.2 ht.1
    simpa using this
  · have := Λ₁.add_mem h1.1 h2.1
    convert this using 1; abel
end Formalism.L2.Th1.H.Tri
