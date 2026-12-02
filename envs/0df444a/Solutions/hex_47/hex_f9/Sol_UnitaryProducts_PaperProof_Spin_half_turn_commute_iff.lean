-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.half_turn_commute_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:42.819748+00:00
-- url     : https://prove2.me/submissions/c37b76aa-3f1a-4112-bc4a-f2691d1ce42f

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
public import Theorems.hex_b7.hex_d4.Thm_UnitaryProducts_PaperProof_Spin_axis_commutator
public import Theorems.hex_89.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_norm_Z
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (a b : ℝ) :
    Commute ((-I) • axis a) ((-I) • axis b) ↔ Real.sin (b - a) = 0 := by
  change ((-I) • axis a) * ((-I) • axis b) = ((-I) • axis b) * ((-I) • axis a) ↔ _
  rw [← sub_eq_zero]
  have he : ((-I) • axis a) * ((-I) • axis b) -
      ((-I) • axis b) * ((-I) • axis a) = -(axis a * axis b - axis b * axis a) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
      neg_one_smul, neg_sub_neg]
    abel
  rw [he, neg_eq_zero, axis_commutator, smul_eq_zero]
  have hz : Z ≠ 0 := by
    intro hh
    have hh' := congrArg norm hh
    rw [norm_Z, norm_zero] at hh'
    norm_num at hh'
  simp [hz, mul_eq_zero, Complex.I_ne_zero, -Complex.ofReal_sin]
end UnitaryProducts.PaperProof.Spin
