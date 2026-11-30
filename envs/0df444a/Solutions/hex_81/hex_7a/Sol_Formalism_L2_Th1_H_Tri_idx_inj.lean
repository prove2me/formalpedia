-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.idx_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:42.71838+00:00
-- url     : https://prove2.me/submissions/c3764a5e-a477-41ba-a51f-20cab22fca9b

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_c7.hex_f0.Thm_Formalism_L2_Th1_H_Tri_mem_idx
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
theorem _root_.solution {Λ₁ Λ₂ Λ₃ : AddSubgroup V} {S₂ S₃ : Finset V} (hS₂ : IsReps Λ₁ Λ₂ S₂)
    (hS₃ : IsReps Λ₂ Λ₃ S₃) {p q : V × V} (hp : p ∈ idx Λ₁ S₂ S₃) (hq : q ∈ idx Λ₁ S₂ S₃)
    (h : p - q ∈ triv Λ₁ Λ₂ Λ₃) : p = q := by
  obtain ⟨a, b, _⟩ := mem_idx.1 hp
  obtain ⟨a', b', _⟩ := mem_idx.1 hq
  obtain ⟨h1, h2⟩ := h
  have e1 : p.1 = q.1 := hS₃.2.1 _ a _ a' h1.1
  have e2 : p.2 = q.2 := by
    refine hS₂.2.1 _ b _ b' ?_
    have := h2.1
    simpa [e1] using this
  exact Prod.ext e1 e2
end Formalism.L2.Th1.H.Tri
