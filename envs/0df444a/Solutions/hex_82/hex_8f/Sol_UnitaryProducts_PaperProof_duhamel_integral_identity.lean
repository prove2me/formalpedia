-- Prove2me | solution 1 for UnitaryProducts.PaperProof.duhamel_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:29.579184+00:00
-- url     : https://prove2.me/submissions/16f12b51-e5eb-41f3-bd89-59849d9f960b

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Theorems.hex_d1.hex_ce.Thm_UnitaryProducts_Paper_comparison_with_jumps
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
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
    star (U b) * V b - 1 = ∫ t in a..b, I • (star (U t) * (K t - G t) * V t) := by
  -- One piece, with endpoints a and b, zero correction, and residual K - G.
  have hp : Monotone (fun j : ℕ ↦ if j = 0 then a else b) := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have hidentity := comparison_with_jumps 0 (fun j ↦ if j = 0 then a else b) hp
    (by simp) (by simp) K G U V (fun t ↦ K t - G t) (fun _ _ ↦ 0)
    ∅ countable_empty hU hV
    ((hKr.intervalIntegrable_on hab).sub (hGr.intervalIntegrable_on hab))
    (fun _ _ ↦ continuousOn_const) (by intro _ _ t _ _; simpa using hasDerivAt_const t (0 : 𝕄))
  simpa only [smul_zero, mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero] using
    hidentity
end UnitaryProducts.PaperProof
