-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.evol_involution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:38:03.557077+00:00
-- url     : https://prove2.me/submissions/b468468a-33fe-44a8-9851-90a82a65c86e

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {d : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ} (hN : N.IsHermitian) (hNN : N * N = 1)
    (a : ℝ) :
    evol N a = (Real.cos a : ℂ) • 1 - (I * Real.sin a) • N := by
  have hnormal : IsStarNormal N := hN.isSelfAdjoint.isStarNormal
  have hspectrum (z : ℂ) (hz : z ∈ spectrum ℂ N) : z = 1 ∨ z = -1 := by
    have hs := spectrum.pow_mem_pow N 2 hz
    rw [pow_two, hNN, spectrum.one_eq, Set.mem_singleton_iff] at hs
    exact sq_eq_one_iff.mp hs
  have he : evol N a = cfc (fun z : ℂ ↦ Complex.exp ((-I * a) * z)) N := by
    rw [cfc_comp_const_mul (-I * a) Complex.exp N Complex.continuous_exp.continuousOn,
      CFC.complex_exp_eq_normedSpace_exp]
    unfold evol
    congr 1
    rw [← smul_assoc, Complex.real_smul]
    congr 1
    ring
  rw [he]
  calc
    _ = cfc (fun z : ℂ ↦ (Real.cos a : ℂ) - (I * Real.sin a) * z) N := by
      apply cfc_congr
      intro z hz
      rcases hspectrum z hz with rfl | rfl
      · dsimp only
        rw [mul_one, show -I * (a : ℂ) = (-a : ℂ) * I by ring,
          Complex.exp_mul_I]
        simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        ring
      · dsimp only
        rw [show (-I * (a : ℂ)) * (-1) = (a : ℂ) * I by ring, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
    _ = _ := by
      rw [cfc_sub (fun _ : ℂ ↦ (Real.cos a : ℂ))
        (fun z : ℂ ↦ (I * Real.sin a) * z) N continuousOn_const
        (continuous_const.mul continuous_id).continuousOn,
        cfc_const _ N hnormal, cfc_const_mul_id _ N hnormal, Algebra.algebraMap_eq_smul_one]
end UnitaryProducts.PaperProof.Spin
