-- Prove2me | solution 1 for Formalism.L2.Th1.H.UC.data_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:06:54.83025+00:00
-- url     : https://prove2.me/submissions/84b4be81-ea41-474c-b194-16f666f477e9

import Definitions.hex_68.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DiagIntegrable
import Definitions.hex_02.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SelfDualCovolumeProof
import Theorems.hex_8e.hex_6e.Thm_Formalism_L2_Th1_H_UC_img_neg
import Theorems.hex_e1.hex_b3.Thm_Formalism_L2_Th1_H_UC_relIdx_self
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_93.hex_4e.Thm_Formalism_L2_Th1_H_semiCharBasic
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
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.UC
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.UC
theorem _root_.solution {H : Sesq V} {Λ : AddSubgroup V} {α : V → ℂ} (hH : IsHerm H) (hP : IsPosDef H)
    (hsd : IsSelfDual H Λ) (hα : IsSemiChar H Λ α) :
    UnitaryData H Λ α (LinearEquiv.neg ℂ) (LinearEquiv.smulOfNeZero ℂ V 2 two_ne_zero) where
  herm := hH
  pos := hP
  selfDual := hsd
  semi := hα
  isom := by
    intro x y
    simp
  semi' := by rw [img_neg]; exact hα
  inv := fun x hx => (semiCharBasic V H hH Λ α hα).2.1 x hx
  idx₁ := by rw [img_neg, relIdx_self]; exact one_ne_zero
  idx₂ := by rw [img_neg, relIdx_self]; exact one_ne_zero
  cay := by
    intro x
    simp [two_smul]
end Formalism.L2.Th1.H.UC
