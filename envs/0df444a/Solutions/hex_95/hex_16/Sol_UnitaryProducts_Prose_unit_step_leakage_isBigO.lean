-- Prove2me | solution 1 for UnitaryProducts.Prose.unit_step_leakage_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:15.460179+00:00
-- url     : https://prove2.me/submissions/eda6b359-0ef5-47e6-88fa-1a97df0077aa

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_8d.hex_d7.Thm_UnitaryProducts_PaperProof_cor_unit_transfer_bounds
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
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
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d]
    (H : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hd : DifferentiableOn ℝ H (Icc (0 : ℝ) 1)) (h w C : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ h * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1))
    (hC : ∀ T : ℕ, 0 < T → ‖(1 - Q) * U T T * P‖ ≤ C / T) :
    Asymptotics.IsBigO atTop (fun T : ℕ ↦ ‖(1 - Q) * (unitProduct H T).1 * P‖)
      (fun T : ℕ ↦ (1 : ℝ) / T) := by
  let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
  let c₀ := Nf w - Nf (w / 2) / 2
  let c₁ := c₀ / 4 + 1 / 64
  let Hd := derivWithin H (Icc (0 : ℝ) 1)
  let K := c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * h +
    (c₁ + 2 * frameLip w) * unitSupNorm Hd ^ 2
  apply Asymptotics.IsBigO.of_bound (C + K)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : 0 < T := by omega
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hb := PaperProof.cor_unit_transfer_bounds H (U T) T hTpos hH hd h w hlip hw
    (fun j hj ↦ hwidth _ (walkCubic_sample hj)) (hU T hTpos) id
    (fun _ ↦ rfl) P Q hP hQ hPc hQc
  simp only [show ∀ A : 𝕄, scalarEntryMap id A = A from fun _ ↦ rfl,
    sub_self, norm_zero, Finset.sum_const_zero, zero_add] at hb
  change |‖(1 - Q) * (unitProduct H T).1 * P‖ - ‖(1 - Q) * U T T * P‖| ≤ (1 / T) * K at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hTR)]
  have hbound := (le_abs_self _).trans hb
  calc
    ‖(1 - Q) * (unitProduct H T).1 * P‖ ≤ C / T + (1 / T) * K := by
      linarith [hC T hTpos]
    _ = (C + K) * (1 / T) := by ring
end UnitaryProducts.Prose
