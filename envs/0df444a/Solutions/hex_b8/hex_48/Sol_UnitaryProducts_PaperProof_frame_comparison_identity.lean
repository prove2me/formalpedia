-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_comparison_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:49.848934+00:00
-- url     : https://prove2.me/submissions/7e1ee815-f1fc-4906-8fd5-51863e0e861e

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_4c.hex_db.Thm_UnitaryProducts_PaperProof_frame_first_identity
public import Theorems.hex_74.hex_ca.Thm_UnitaryProducts_PaperProof_frame_product_integral
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    star (U b) * V b - 1 =
      (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t) +
        I • (star (U b) * V b * frameIntegral K G V a b) := by
  rw [frame_first_identity hab hKr hGr hU hV]
  have hparts := congrArg (fun X : 𝕄 ↦ I • X)
    (frame_product_integral hab hKr hGr hU hV)
  simp only [smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul] at hparts
  linear_combination (norm := abel) hparts
end UnitaryProducts.PaperProof
