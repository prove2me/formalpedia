-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.idx_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:47:13.78326+00:00
-- url     : https://prove2.me/submissions/3353b2de-b556-4ed6-b470-3d7867668a15

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_c7.hex_f0.Thm_Formalism_L2_Th1_H_Tri_mem_idx
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
    (hS₃ : IsReps Λ₂ Λ₃ S₃) {p : V × V} (hp : p ∈ pairs Λ₁ Λ₂ Λ₃) :
    ∃ q ∈ idx Λ₁ S₂ S₃, q - p ∈ triv Λ₁ Λ₂ Λ₃ := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨s, hs, hst⟩ := hS₃.2.2 p.1 p1
  have ht3 : p.1 - s ∈ Λ₃ := Λ₃.sub_mem p1 (hS₃.1 _ hs)
  obtain ⟨s₂, hs₂, hsu⟩ := hS₂.2.2 (p.2 + (p.1 - s)) (Λ₂.add_mem p2 hst)
  have hu2 : p.2 + (p.1 - s) - s₂ ∈ Λ₂ := Λ₂.sub_mem (Λ₂.add_mem p2 hst) (hS₂.1 _ hs₂)
  have hsum : s + s₂ ∈ Λ₁ := by
    have := Λ₁.sub_mem p3 hsu
    convert this using 1; abel
  refine ⟨(s, s₂), mem_idx.2 ⟨hs, hs₂, hsum⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := Λ₂.neg_mem hst
    simpa using this
  · have := Λ₃.neg_mem ht3
    simpa using this
  · show (s - p.1) + (s₂ - p.2) ∈ Λ₁
    have e : (s - p.1) + (s₂ - p.2) = -(p.2 + (p.1 - s) - s₂) := by abel
    rw [e]; exact Λ₁.neg_mem hsu
  · show (s - p.1) + (s₂ - p.2) ∈ Λ₂
    have e : (s - p.1) + (s₂ - p.2) = -(p.2 + (p.1 - s) - s₂) := by abel
    rw [e]; exact Λ₂.neg_mem hu2
end Formalism.L2.Th1.H.Tri
