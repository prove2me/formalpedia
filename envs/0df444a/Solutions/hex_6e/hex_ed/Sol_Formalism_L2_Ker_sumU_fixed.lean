-- Prove2me | solution 1 for Formalism.L2.Ker.sumU_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:54.29499+00:00
-- url     : https://prove2.me/submissions/d3ee9912-54a1-42e9-aea3-0640505b1a6b

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_cc.hex_3d.Thm_Formalism_L2_Ker_sum_reps_shift
import Theorems.hex_d4.hex_0f.Thm_Formalism_L2_Th1_H_InterClass_of
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (B Λ : AddSubgroup V) (hB : IsSemiChar H B α) (SB : Finset V)
    (hSB : IsReps Λ B SB) (θ : V → ℂ) (hθ : θ ∈ fixedBy H α Λ) {m : V} (hm : m ∈ B) (z : V) :
    α m * opU H m (sumU H α SB θ) z = sumU H α SB θ z := by
  have h0 : sumU H α SB θ = fun v => ∑ y ∈ SB, (fun w => α y * opU H y θ w) v := rfl
  rw [h0, Inv.opU_finset_sum, Finset.mul_sum]
  have h1 : ∀ y ∈ SB, α m * opU H m (fun w => α y * opU H y θ w) z = α (m + y) * opU H (m + y) θ z :=
    fun y hy => semicharacterHom V H hH B α hB m hm y (hSB.1 y hy) θ z
  rw [Finset.sum_congr rfl h1]
  exact sum_reps_shift hSB (fun y => α y * opU H y θ z)
    (fun x hx y hy hyΛ => InterClass_of semicharacterHom V H hH Λ B α hB θ hθ x hx y hy hyΛ z) hm
end Formalism.L2.Ker
