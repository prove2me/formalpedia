-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.smul_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:22.336684+00:00
-- url     : https://prove2.me/submissions/f71570b4-6fc3-485d-a076-fe695a24cb6e

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e1.hex_3e.Thm_Formalism_L2_Th1_H_stdH_apply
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (L : PeriodPair) (m : Type) [Fintype m] [DecidableEq m] (c : ℂ) (hc : c * conj c = 1) :
    ∀ x y : m → ℂ, stdH L m (c • x) (c • y) = stdH L m x y := by
  intro x y
  rw [stdH_apply, stdH_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Formalism.L2.Th1.F.herm, Pi.smul_apply, smul_eq_mul, map_mul]
  calc c * x i * (conj c * conj (y i)) / ((Formalism.L2.Th1.F.area L : ℝ) : ℂ)
      = (c * conj c) * (x i * conj (y i) / ((Formalism.L2.Th1.F.area L : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hc, one_mul]
end Formalism.L2.Th1.H.Inh
