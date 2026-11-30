-- Prove2me | solution 1 for Formalism.L2.Th1.H.CharacterSumTripleLemmas.move_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:59:37.335513+00:00
-- url     : https://prove2.me/submissions/27def64e-a287-4672-b455-cd17bd2249fc

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_d6.hex_cf.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_altE_add_right
import Theorems.hex_cd.hex_1d.Thm_Formalism_L2_Th1_E_OperatorUThetaLemmas_opU_const_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_d4.hex_8d.Thm_Formalism_L2_Th1_F_opUComm
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_e5.hex_ff.Thm_Formalism_L2_Th1_H_opUComm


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.CharacterSumTripleLemmas
theorem _root_.solution {H : Sesq V} (hH : IsHerm H) (α : V → ℂ) (F : V → ℂ) (x z y : V)
    (hx : ∀ w, α x * opU H x F w = F w) (v : V) :
    α x * opU H x (opU H z (opU H y F)) v
      = Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x (z + y) : ℂ)) * opU H z (opU H y F) v := by
  rw [(opUComm V H hH (opU H y F) v).2 x z]
  have e1 : opU H x (opU H y F)
      = fun w => Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x y : ℂ)) * opU H y (opU H x F) w :=
    funext fun w => (opUComm V H hH F w).2 x y
  rw [e1, opU_const_mul]
  have e2 : α x * opU H z (opU H y (opU H x F)) v = opU H z (opU H y F) v := by
    rw [← opU_const_mul]
    congr 1
    funext w
    rw [← opU_const_mul]
    congr 1
    funext u
    exact hx u
  rw [altE_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  linear_combination (Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x z : ℂ)) *
    Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x y : ℂ))) * e2
end Formalism.L2.Th1.H.CharacterSumTripleLemmas
