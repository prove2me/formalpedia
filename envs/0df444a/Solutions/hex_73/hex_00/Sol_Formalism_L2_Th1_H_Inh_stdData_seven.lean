-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.stdData_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:30.322127+00:00
-- url     : https://prove2.me/submissions/a66f0d32-feba-428c-b807-28f88edb6f61

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_b6.hex_b0.Thm_Formalism_L2_Th1_H_Inh_fourth_power_standard_lattice
import Theorems.hex_b3.hex_2d.Thm_Formalism_L2_Th1_H_Inh_th_stable_std
import Theorems.hex_d8.hex_01.Thm_P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88
import Theorems.hex_ef.hex_64.Thm_P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273
import Theorems.hex_28.hex_e7.Thm_Formalism_L2_Th1_H_Inh_gU_isom
import Theorems.hex_64.hex_15.Thm_Formalism_L2_Th1_H_CmData_stdData_cm
import Theorems.hex_d9.hex_24.Thm_Formalism_L2_Th1_H_stdSelfDual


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
variable (n : Type) [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution :
    StdData L7 1 (((Formalism.L2.Th1.F.area L7 : ℝ) : ℂ)⁻¹ • (1 : Matrix n n ℂ)) (stdLat L7 n)
      (alphaQ (Real.sqrt (7 : ℕ) / 2) (matH (((Formalism.L2.Th1.F.area L7 : ℝ) : ℂ)⁻¹ • (1 : Matrix n n ℂ))))
      (alphaQ (Real.sqrt (7 : ℕ) / 2) (stdH L7 (Fin 4 × n))) (gU n) := by
  have h := CmData.stdData_cm 1 1 2 7 one_pos (by norm_num) 1 one_ne_zero (by norm_num) (by decide) (by norm_num)
    _ _ _ (gU_isom n) (stdSelfDual L7 n) (fun x hx => th_stable_std hx)
    (by rw [fourth_power_standard_lattice]; exact idxU₁ _) (by rw [fourth_power_standard_lattice]; exact idxU₂ _)
  have e : (1 : ℂ) * ((1 : ℕ) : ℂ) = 1 := by norm_num
  rw [e] at h
  exact h
end Formalism.L2.Th1.H.Inh
