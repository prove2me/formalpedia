-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:58.988696+00:00
-- url     : https://prove2.me/submissions/73ed2e4f-d280-4d32-bd34-3f02150cf778

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_5e.hex_ba.Thm_UnitaryProducts_PaperProof_Spin_evol_spectrum
public import Theorems.hex_89.hex_63.Thm_UnitaryProducts_PaperProof_Spin_family_spectrum
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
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
theorem _root_.solution (θ s : ℝ) :
    evol (family (2 * π) θ s) 1 = -1 := by
  have hH := family_hermitian (2 * π) θ s
  have hn := isStarNormal_of_mem_unitary (evol_mem_unitary hH 1)
  have hm : Complex.exp (-I * (π : ℂ)) = -1 := by
    rw [show -I * (π : ℂ) = ((-π : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  have hp : Complex.exp (I * (π : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hspec : spectrum ℂ (evol (family (2 * π) θ s) 1) = {(-1 : ℂ)} := by
    rw [evol_spectrum _ hH, family_spectrum, Set.image_pair]
    norm_num only [Complex.ofReal_one, mul_one,
      show (2 * π / 2 : ℝ) = π by ring]
    rw [hm, show (-I) * (-(π : ℂ)) = I * (π : ℂ) by ring, hp]
    simp
  have hh := CFC.eq_algebraMap_of_spectrum_subset_singleton
    (evol (family (2 * π) θ s) 1) (-1 : ℂ) hspec.subset hn
  simpa using hh
end UnitaryProducts.PaperProof.Spin
