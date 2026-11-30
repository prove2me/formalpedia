-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:50:59.721156+00:00
-- url     : https://prove2.me/submissions/10aca009-33a8-46c2-a1e5-e17af84ba08d

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_42.hex_31.Thm_GroundTheory_Automorphic_FourierWhittaker_isLastRowUnit_blockMat
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_FourierWhittaker_isLastRowUnit_colX
import Theorems.hex_29.hex_f9.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_self
import Theorems.hex_39.hex_17.Thm_GroundTheory_Automorphic_FourierWhittaker_stepCoeff_diagonal_blockGL
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_ad.hex_9a.Thm_GroundTheory_Automorphic_FourierWhittaker_blockGL_blockGL
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_b4.hex_04.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_eq_blockGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL



set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
open AutomorphicForm
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsLeftInvariant ϕ) :
    ∀ (m j : ℕ), n - j = m → ∀ (hj : j ≤ n) (h : GL (Fin j) K),
      (IsLastRowUnit (h : Matrix (Fin j) (Fin j) K) ∨ j = n) → ∀ g,
        partialCoeff ϕ j (AdelicGLn.diagonal K n (blockGL hj h) * g) = partialCoeff ϕ j g := by
  intro m
  induction m with
  | zero =>
    intro j hjm hj h _ g
    obtain rfl : j = n := by omega
    rw [partialCoeff_self]
    have : blockGL hj h = h := Units.ext (by rw [coe_blockGL]; exact blockMat_self _)
    rw [this, hϕ]
  | succ m ih =>
    intro j hjm hj h hh g
    have hjn : j < n := by omega
    have hlast : IsLastRowUnit (h : Matrix (Fin j) (Fin j) K) := hh.resolve_right (by omega)
    rw [partialCoeff_of_lt ϕ hjn]
    have hB : ∀ g, partialCoeff ϕ (j + 1) (AdelicGLn.diagonal K n (blockGL hjn.le h) * g) =
        partialCoeff ϕ (j + 1) g := by
      intro g
      rw [← blockGL_blockGL (Nat.le_succ j) hjn]
      exact ih (j + 1) (by omega) hjn _ (Or.inl (isLastRowUnit_blockMat _)) g
    have hC : ∀ (ξ : Fin j → K) g, partialCoeff ϕ (j + 1) (AdelicGLn.diagonal K n (colGL j ξ) * g) =
        partialCoeff ϕ (j + 1) g := by
      intro ξ g
      rw [colGL_eq_blockGL (Nat.lt_succ_self j) hjn]
      exact ih (j + 1) (by omega) hjn _ (Or.inl (isLastRowUnit_colX _)) g
    rw [stepCoeff_diagonal_blockGL hjn h hB hC g, hlast]
    rfl
end GroundTheory.Automorphic.FourierWhittaker
