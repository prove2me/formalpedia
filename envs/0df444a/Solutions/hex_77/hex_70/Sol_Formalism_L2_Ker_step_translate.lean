-- Prove2me | solution 1 for Formalism.L2.Ker.step_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:39.674305+00:00
-- url     : https://prove2.me/submissions/40b0295c-d621-48e1-b1be-62bd3b3c8eab

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_6f.hex_b2.Thm_Formalism_L2_Ker_bracket_commutation
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum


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
theorem _root_.solution (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (Λ : AddSubgroup V) (vol : ℝ) (SA SB : Finset V) (Φ θ : V → ℂ)
    (hθ : θ ∈ fixedBy H α Λ) {x : V} (hx : x ∈ Λ) (z : V) :
    α x * opU H x (xiS H α vol SA SB Φ θ) z = ∑ y ∈ SB, brk H y x * (hatS H vol SA Φ y * α y * opU H y θ z) := by
  have h0 : xiS H α vol SA SB Φ θ = fun v => ∑ y ∈ SB, (fun w => (hatS H vol SA Φ y * α y) * opU H y θ w) v := rfl
  rw [h0, Inv.opU_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Inv.opU_const_mul, (bracket_commutation V H hH).1 y x θ z]
  have h1 : α x * opU H y (opU H x θ) z = opU H y θ z := by
    rw [← Inv.opU_const_mul]
    have : (fun v => α x * opU H x θ v) = θ := funext fun v => hθ x hx v
    rw [this]
  rw [← h1]; ring
end Formalism.L2.Ker
