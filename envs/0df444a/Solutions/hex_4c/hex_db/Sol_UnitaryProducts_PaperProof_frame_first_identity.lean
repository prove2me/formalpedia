-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_first_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:04.013228+00:00
-- url     : https://prove2.me/submissions/b96018c8-90a9-424f-a8a8-c606603d3f72

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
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
      I • ∫ t in a..b, star (U t) * V t * frameIntegrand K G V t := by
  have hp : Monotone (fun j : ℕ ↦ if j = 0 then a else b) := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have hid := comparison_with_jumps 0 (fun j ↦ if j = 0 then a else b) hp
    (by simp) (by simp) K G U V (fun t ↦ K t - G t) (fun _ _ ↦ 0)
    ∅ countable_empty hU hV
    ((hKr.intervalIntegrable_on hab).sub (hGr.intervalIntegrable_on hab))
    (fun _ _ ↦ continuousOn_const)
    (by intro _ _ t _ _; simpa using hasDerivAt_const t (0 : 𝕄))
  simp only [smul_zero, mul_zero, zero_mul, sub_zero, add_zero,
    Finset.sum_const_zero] at hid
  rw [← intervalIntegral.integral_smul]
  refine hid.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
  have hVV : V t * star (V t) = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_unitaryGroup_iff'.mpr (hV.2.2.1 t (by simpa [uIcc_of_le hab] using ht)))
  simp only [frameIntegrand, mul_assoc]
  rw [← mul_assoc (V t) (star (V t)), hVV, one_mul]
end UnitaryProducts.PaperProof
