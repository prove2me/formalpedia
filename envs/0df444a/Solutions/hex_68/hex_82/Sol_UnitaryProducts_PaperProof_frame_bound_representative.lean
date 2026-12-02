-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_bound_representative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:48.432732+00:00
-- url     : https://prove2.me/submissions/3b1080fe-e610-45c7-9eb7-c3eb91066825

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_b8.hex_48.Thm_UnitaryProducts_PaperProof_frame_comparison_identity
public import Theorems.hex_cc.hex_1d.Thm_UnitaryProducts_Prose_unitary_difference_norm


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
    |‖V b - U b‖ - ‖frameIntegral K G V a b‖| ≤
      ‖∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t‖ ∧
    ‖∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t‖ ≤
      ∫ t in a..b, ‖frameIntegrand K G V t * frameIntegral K G V a t‖ := by
  have mem (W : 𝕄) := (Matrix.mem_unitaryGroup_iff' (A := W)).mpr
  have hUb := mem _ (hU.2.2.1 b ⟨hab, le_rfl⟩)
  have hVb := mem _ (hV.2.2.1 b ⟨hab, le_rfl⟩)
  have hnorm := Prose.unitary_difference_norm ⟨U b, hUb⟩ (V b)
  have hlast : ‖I • (star (U b) * V b * frameIntegral K G V a b)‖ =
      ‖frameIntegral K G V a b‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, mul_assoc,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hUb),
      CStarRing.norm_mem_unitary_mul _ hVb]
  constructor
  · have hrev := abs_norm_sub_norm_le (star (U b) * V b - 1)
      (I • (star (U b) * V b * frameIntegral K G V a b))
    rw [← hnorm, hlast, frame_comparison_identity hab hKr hGr hU hV, add_sub_cancel_right] at hrev
    exact hrev
  · refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
      (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [uIcc_of_le hab] at ht
    rw [mul_assoc, mul_assoc, CStarRing.norm_mem_unitary_mul _
      (Unitary.star_mem (mem _ (hU.2.2.1 t ht))),
      CStarRing.norm_mem_unitary_mul _ (mem _ (hV.2.2.1 t ht))]
end UnitaryProducts.PaperProof
