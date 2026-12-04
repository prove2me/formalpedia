-- Prove2me | solution 1 for Formalism.L2.Ker.twist_induced_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:19:20.49313+00:00
-- url     : https://prove2.me/submissions/0e590dec-08b3-41d8-8cbd-fb75e6f40e03

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_e0.hex_0c.Thm_Formalism_L2_Ker_twist_induced_vanish
import Theorems.hex_6e.hex_ed.Thm_Formalism_L2_Ker_sumU_fixed
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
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
theorem _root_.solution : XiIndClass := by
  intro V _ _ H α A B Λ hyp SA SB hSA hSB vol θ hθ s hs m hm hmB z
  have hz := twist_induced_vanish V H α A B Λ hyp SA SB hSA hSB vol θ
  obtain ⟨hH, hA, hB, -, -, -⟩ := hyp
  have hneg := (semicharacterBasic V H hH A α hA).2.1
  have hnegB := (semicharacterBasic V H hH B α hB).2.1
  set G := xiS H α vol SA SB (indL B) θ with hG
  have hfix : (fun v => α (-m) * opU H (-m) G v) = G := by
    funext v
    have hG' : G = fun w => ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * (((vol : ℝ) : ℂ) / (SA.card : ℂ)) * sumU H α SB θ w := funext hz
    rw [hG', Inv.opU_const_mul, mul_left_comm, sumU_fixed H hH α B Λ hB SB hSB θ hθ (B.neg_mem hmB)]
  have h1 := semicharacterHom V H hH A α hA (-s) (A.neg_mem hs) (-m) (A.neg_mem hm) G z
  rw [hfix] at h1
  show α (s + m) * opU H (-(s + m)) G z = α s * opU H (-s) G z
  rw [← hneg (s + m) (A.add_mem hs hm), neg_add, ← h1, hneg s hs]
end Formalism.L2.Ker
