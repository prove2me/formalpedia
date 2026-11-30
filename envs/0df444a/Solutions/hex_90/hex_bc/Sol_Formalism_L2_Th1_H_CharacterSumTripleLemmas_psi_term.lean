-- Prove2me | solution 1 for Formalism.L2.Th1.H.CharacterSumTripleLemmas.psi_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:59:39.37754+00:00
-- url     : https://prove2.me/submissions/5093151d-a3c4-47ae-9ed6-ef56b8ac4eb7

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_4b.hex_2c.Thm_Formalism_L2_Th1_F_opUMul
import Theorems.hex_a5.hex_a8.Thm_Formalism_L2_Th1_H_opUMul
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
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.CharacterSumTripleLemmas
theorem _root_.solution {H : Sesq V} (hH : IsHerm H) {α : V → ℂ} {Λ : AddSubgroup V} (hα : IsSemiChar H Λ α)
    {F : V → ℂ} (hF : F ∈ fixedBy H α Λ) {z y : V} (hzy : z + y ∈ Λ) (v : V) :
    α z * α y * opU H z (opU H y F) v = psiT H α z y * F v := by
  rw [opUMul V H hH z y F v]
  have h1 := hF (z + y) hzy v
  have h2 : α (z + y) * α (z + y) = 1 := by
    rcases hα.1 (z + y) hzy with h | h <;> rw [h] <;> norm_num
  have h3 : opU H (z + y) F v = α (z + y) * F v := by
    linear_combination (-opU H (z + y) F v) * h2 + α (z + y) * h1
  rw [h3]
  simp only [psiT]
  ring
end Formalism.L2.Th1.H.CharacterSumTripleLemmas
