-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_hamiltonian_cell_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:24.658629+00:00
-- url     : https://prove2.me/submissions/30978184-cbed-4584-9256-1256f01fb6b9

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_86.hex_c0.Thm_UnitaryProducts_PaperProof_jump_increment_eq_integral
public import Theorems.hex_ed.hex_a9.Thm_UnitaryProducts_PaperProof_jump_average_endpoint_errors
public import Theorems.hex_66.hex_a0.Thm_UnitaryProducts_PaperProof_affine_jump_outer_bounds
public import Theorems.hex_fc.hex_29.Thm_UnitaryProducts_PaperProof_affine_self_variation
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {H Hd : ℝ → 𝕄}
    (hH : ∀ s ∈ J, (H s).IsHermitian)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {L h w η : ℝ} (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L)
    (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hη : 0 ≤ η)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hAw : ∀ p q, |(hH a ha).eigenvalues p - (hH a ha).eigenvalues q| ≤ w)
    (hBw : ∀ p q, |(hH b hb).eigenvalues p - (hH b hb).eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment (H a) (H b) t) (H b - H a)) J s‖ ≤
        η * ‖H b - H a‖ ^ 2) :
    ‖frameOp (H b) (Hd b) - frameOp (H a) (Hd a)‖ ≤
      (frameBound w * h + η * L ^ 2) * (b - a) := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hsub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hc : ContinuousOn Hd J := continuousOn_of_norm_sub_le hlip
  have hmean := jump_increment_eq_integral hd hc ha hb hab.le
  let D : 𝕄 := (1 / (b - a)) • (H b - H a)
  have herrors : ‖Hd b - D‖ ≤ h * (b - a) / 2 ∧ ‖D - Hd a‖ ≤ h * (b - a) / 2 := by
    simpa only [D, hmean] using jump_average_endpoint_errors hab (hc.mono hsub)
      (fun s hs t ht ↦ hlip s (hsub hs) t (hsub ht))
  have hmiddle := affine_self_variation (hH a ha) (hH b hb) hw hAw hBw hpoint
  have hdiff : ‖H b - H a‖ ≤ L * (b - a) := by
    simpa only [abs_of_pos hlen] using norm_sub_le_of_derivWithin_le hd hbd a ha b hb
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbd a ha)
  have hscaled : ‖frameOp (H b) D - frameOp (H a) D‖ ≤ η * L ^ 2 * (b - a) := by
    have heq : frameOp (H b) D - frameOp (H a) D =
        (1 / (b - a)) • (frameOp (H b) (H b - H a) - frameOp (H a) (H b - H a)) := by
      simp only [D, frameOp]
      rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, smul_sub]
    rw [heq, norm_smul_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / (b - a)) * (η * ‖H b - H a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmiddle (by positivity)
      _ ≤ (1 / (b - a)) * (η * (L * (b - a)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) hη)
          (by positivity)
      _ = _ := by field_simp
  have hout := affine_jump_outer_bounds (Da := Hd a) (Db := Hd b) (Ea := D) (Eb := D)
    (hH a ha) (hH b hb) hw0 hw hAw hBw
  calc
    _ ≤ frameBound w * (‖Hd b - D‖ + ‖D - Hd a‖) +
        ‖frameOp (H b) D - frameOp (H a) D‖ := hout
    _ ≤ frameBound w * (h * (b - a) / 2 + h * (b - a) / 2) +
        η * L ^ 2 * (b - a) := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add herrors.1 herrors.2) (frameBound_nonneg hw0)) hscaled
    _ = _ := by ring
end UnitaryProducts.PaperProof
