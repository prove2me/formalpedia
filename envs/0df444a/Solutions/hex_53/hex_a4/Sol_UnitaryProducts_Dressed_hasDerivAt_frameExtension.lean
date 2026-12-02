-- Prove2me | solution 1 for UnitaryProducts.Dressed.hasDerivAt_frameExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:02.946163+00:00
-- url     : https://prove2.me/submissions/01dee002-ea37-4e79-aceb-f983b2af1ad9

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_c1.hex_e9.Thm_UnitaryProducts_Dressed_hasDerivAt_cellPrimitive
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D Ybar : 𝕄) (t : ℝ) :
    HasDerivAt (frameExtension h D Ybar)
      ((t-1/2) • D - I • (h * frameExtension h D Ybar t - frameExtension h D Ybar t * h)) t := by
  have hn : HasDerivAt (fun s : ℝ ↦ evol h (-s)) (I • (h * evol h (-t))) t := by
    refine ((hasDerivAt_evol h (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [neg_one_smul, smul_mul_assoc, neg_smul, neg_neg]
  have hinv : evol h t * evol h (-t) = 1 := by rw [← evol_add, add_neg_cancel, evol_zero]
  have hc := ((Commute.smul_left_iff₀ (neg_ne_zero.mpr I_ne_zero)).mp (commute_evol h (-t))).eq.symm
  have he : evol h t * ((t-1/2) • (evol h (-t) * D * evol h t)) * evol h (-t) = (t-1/2) • D := by
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hinv, one_mul]
    rw [mul_assoc D, hinv, mul_one]
  refine (((hasDerivAt_evol h t).mul
    ((hasDerivAt_const t Ybar).add (hasDerivAt_cellPrimitive h D t))).mul hn).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [zero_add, add_mul, mul_add, he, frameExtension]
  simp only [mul_smul_comm, smul_sub, neg_smul, mul_assoc]
  rw [← hc]
  simp only [mul_add, add_mul, smul_add, smul_mul_assoc, neg_mul, mul_assoc]
  abel
end UnitaryProducts.Dressed
