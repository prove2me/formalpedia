-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.evol_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:38.140045+00:00
-- url     : https://prove2.me/submissions/8c65a6cc-4a4b-4db9-b554-83b4e7dce7b3

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn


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
theorem _root_.solution {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    spectrum ℂ (evol H t) = (fun z : ℂ ↦ Complex.exp ((-I * t) * z)) '' spectrum ℂ H := by
  have hn : IsStarNormal H := hH.isSelfAdjoint.isStarNormal
  have he : evol H t = cfc (fun z : ℂ ↦ Complex.exp ((-I * t) * z)) H := by
    rw [cfc_comp_const_mul (-I * t) Complex.exp H Complex.continuous_exp.continuousOn,
      CFC.complex_exp_eq_normedSpace_exp]
    unfold evol
    congr 1
    rw [← smul_assoc, Complex.real_smul]
    congr 1
    ring
  rw [he]
  exact cfc_map_spectrum (fun z : ℂ ↦ Complex.exp ((-I * t) * z)) H hn
    ((continuous_const.mul continuous_id).cexp.continuousOn)
end UnitaryProducts.PaperProof.Spin
