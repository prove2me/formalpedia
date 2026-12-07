-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_LFunction_one_eq_e39afc2d3fd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:45.059647+00:00
-- url     : https://prove2.me/submissions/1286ed14-1d0c-4107-b4e9-aec110ed69f6

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Theorems.hex_19.hex_27.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_discr_neg_3b16cd5a3de0
import Theorems.hex_34.hex_50.Thm_GroundTheory_Global_Quadratic_classNumber_eq_of_discr_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
theorem _root_.solution (S : PrimeDiscriminant K) :
    DirichletCharacter.LFunction (Quadratic.kronecker K) 1 =
      (((Units.torsionOrder K : ℝ)⁻¹ * (2 / Real.sqrt S.d) * classNumber K * π : ℝ) : ℂ) := by
  have hcn := Quadratic.classNumber_eq_of_discr_neg K (discr_neg S)
  have habs : |((discr K : ℤ) : ℝ)| = S.d := by
    rw [S.discr_eq]; push_cast; rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
  rw [habs] at hcn
  have hd : (0 : ℝ) < S.d := by exact_mod_cast S.prime.pos
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := by exact_mod_cast Units.torsionOrder_ne_zero K
  have hs : ((Real.sqrt S.d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [hcn]
  field_simp
end GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
