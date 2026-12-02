-- Prove2me | solution 1 for UnitaryProducts.PaperProof.eigenbasis_derivative_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:24.961014+00:00
-- url     : https://prove2.me/submissions/6cb949c8-53d0-4b7d-95e1-7fcebe0d239b

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H W D : ℝ → 𝕄) (Hd Wd : 𝕄)
    (eig deig : Fin d → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : HasDerivWithinAt H Hd (Icc 0 1) s)
    (hW : HasDerivWithinAt W Wd (Icc 0 1) s)
    (hD : HasDerivWithinAt D (Matrix.diagonal deig) (Icc 0 1) s)
    (heig : ∀ t ∈ Icc (0 : ℝ) 1, H t * W t = W t * D t)
    (hdiag : D s = Matrix.diagonal eig) (hunit : W s ∈ unitary 𝕄)
    {p q : Fin d} (hpq : p ≠ q) :
    (star (W s) * Hd * W s) p q =
      (eig q - eig p) * (star (W s) * Wd) p q := by
  have hl := hH.mul hW
  have hr := hW.mul hD
  have hr' : HasDerivWithinAt (fun t ↦ H t * W t)
      (Wd * D s + W s * Matrix.diagonal deig) (Icc 0 1) s :=
    hr.congr (fun t ht ↦ heig t ht) (heig s hs)
  have hder := (hl.derivWithin (uniqueDiffOn_Icc_zero_one s hs)).symm.trans
    (hr'.derivWithin (uniqueDiffOn_Icc_zero_one s hs))
  have hu := (Unitary.mem_iff.mp hunit)
  have hleft : star (W s) * H s = D s * star (W s) := by
    calc
      star (W s) * H s = star (W s) * H s * (W s * star (W s)) := by
        rw [hu.2, mul_one]
      _ = star (W s) * (H s * W s) * star (W s) := by simp only [mul_assoc]
      _ = D s * star (W s) := by rw [heig s hs]; simp only [← mul_assoc, hu.1, one_mul]
  have hmatrix := congrArg (fun A : 𝕄 ↦ star (W s) * A) hder
  simp only [mul_add, ← mul_assoc, hu.1, one_mul, hleft, hdiag] at hmatrix
  rw [mul_assoc (Matrix.diagonal eig) (star (W s)) Wd] at hmatrix
  have hentry := congrFun (congrFun hmatrix p) q
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_ne _ hpq] at hentry
  linear_combination hentry
end UnitaryProducts.PaperProof
