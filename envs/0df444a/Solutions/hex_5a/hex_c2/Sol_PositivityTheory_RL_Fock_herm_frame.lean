-- Prove2me | solution 1 for PositivityTheory.RL.Fock.herm_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:17:23.143917+00:00
-- url     : https://prove2.me/submissions/cefce663-e0b6-4f0a-90e3-8e1f58306070

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_e9.hex_2c.Thm_PositivityTheory_RL_Fock_map_star_mul
import Theorems.hex_46.hex_5a.Thm_PositivityTheory_RL_Fock_trace_J
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {P Q R S : ℕ} {W : Type}
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {MA : Matrix α α ℂ} {MB : Matrix β β ℂ}
    {a b : ℂ} (hab : a * b = I) {A : Matrix α (Ix P Q) ℂ} {C : Matrix β (Ix R S) ℂ} (hA : IsFrame (a • MA) A)
    (hC : IsFrame (b • MB) C) (c c' : Matrix (Ix P Q) (Ix R S) ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (A * c * Cᵀ) i j * MA i k * MB j l * star ((A * c' * Cᵀ) k l)).re =
      (∑ l, tw1 c l * star (tw1 c' l)).im := by
  have e1 : ∀ u u' : Matrix α β ℂ, ∑ i, ∑ j, ∑ k, ∑ l, u i j * MA i k * MB j l * star (u' k l) =
      (uᵀ * MA * u'.map star * MBᵀ).trace := fun u u' => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have e2 : I * ((A * c * Cᵀ)ᵀ * MA * (A * c' * Cᵀ).map star * MBᵀ).trace = (cᵀ * Jm P Q * c'.map star * (Jm R S)ᵀ).trace := by
    rw [← hA.1, ← hC.1, ← hab]
    simp only [map_star_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, Matrix.transpose_map]
    rw [Matrix.trace_mul_comm C]
    simp only [Matrix.mul_assoc]
    ring
  rw [e1, ← trace_J, ← e2]
  simp
