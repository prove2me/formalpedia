-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.comap_inl_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:06:59.637135+00:00
-- url     : https://prove2.me/submissions/08422df0-47c6-47b9-b3a9-97fe8474fcd3

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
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
theorem _root_.solution (Λ₁ Λ₂ Λ₃ : AddSubgroup V) :
    (triv Λ₁ Λ₂ Λ₃).comap (AddMonoidHom.inl V V) = Λ₁ ⊓ Λ₂ ⊓ Λ₃ := by
  ext x
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x ∈ Λ₂ ⊓ Λ₃ := h1
    have h2' : x + 0 ∈ Λ₁ ⊓ Λ₂ := h2
    rw [add_zero] at h2'
    exact ⟨h2', h1'.2⟩
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨⟨b, c⟩, ?_⟩
    show x + 0 ∈ Λ₁ ⊓ Λ₂
    rw [add_zero]; exact ⟨a, b⟩
end Formalism.L2.Th1.H.Tri
