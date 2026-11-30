-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_MixedCoefficient_proof_37b9244dac57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:10.865408+00:00
-- url     : https://prove2.me/submissions/979d3690-ed13-45cf-8b31-b60f8df4facd

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_15.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PMixedCoefficient
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace MixedCoefficient
theorem _root_.solution : MixedCoefficient.Statement := by
  intro S _ G A₁ A₂ v₁ v₂ h₁ h₂
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | mul_X p i hp =>
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Derivation.leibniz, pderiv_X_self, smul_eq_mul,
        map_add, map_mul, eval_X, Matrix.cons_val_zero, mul_one] at hp ⊢
      have e : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) S) = 0 :=
        pderiv_X_of_ne (by decide)
      rw [e]
      simp only [map_zero, mul_zero, zero_add]
      rw [hp]
      linear_combination (eval ![A₁, A₂] (pderiv 0 p) - v₂ * eval ![A₁, A₂] (pderiv 0 (pderiv 1 p))) * h₁
    · simp only [Fin.mk_one, Fin.isValue, Derivation.leibniz, pderiv_X_self, smul_eq_mul,
        map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hp ⊢
      have e : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) S) = 0 :=
        pderiv_X_of_ne (by decide)
      rw [e]
      simp only [map_zero, mul_zero, zero_add, add_zero]
      rw [hp]
      linear_combination (eval ![A₁, A₂] (pderiv 1 p) - v₁ * eval ![A₁, A₂] (pderiv 0 (pderiv 1 p))) * h₂
end MixedCoefficient
end GroundTheory.Heights₂.Heights.FlagBundles
