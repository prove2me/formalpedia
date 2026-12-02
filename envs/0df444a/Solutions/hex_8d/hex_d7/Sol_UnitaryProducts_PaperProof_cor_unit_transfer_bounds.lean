-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cor_unit_transfer_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:58.290154+00:00
-- url     : https://prove2.me/submissions/510e4bf2-2b79-43c1-9add-101585e10c5e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_b6.hex_a1.Thm_UnitaryProducts_PaperProof_thm_unit_steps_bounds
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (H U : ℝ → 𝕄) (T : ℕ) (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H)
    (hdiff : DifferentiableOn ℝ H (Icc (0 : ℝ) 1))
    (L w : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ L * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (F : ℝ → ℝ) (hF : ∀ x, F (-x) = -F x)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1)) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let c₀ := Nf w - Nf (w / 2) / 2
    let c₁ := c₀ / 4 + 1 / 64
    let Hd := derivWithin H (Icc (0 : ℝ) 1)
    let A := fun s ↦ scalarEntryMap F (H s)
    |‖(1 - Q) * (unitProduct A T).1 * P‖ - ‖(1 - Q) * U T * P‖| ≤
      (∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖) +
      (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * L +
        (c₁ + (2 * frameLip w)) * unitSupNorm Hd ^ 2) := by
  intro Nf c₀ c₁ Hd A
  have htransfer := prop_transfer (U := U T) (W := (unitProduct A T).1)
    hP hQ hP hQ
    (evol_mem_unitary (hH 1 (by norm_num)) (1 / 2))
    (evol_mem_unitary (hH 0 (by norm_num)) (-(1 / 2)))
    (commute_evol_right hQc (1 / 2)).symm
    (commute_evol_right hPc (-(1 / 2))).symm
  simp only [sub_self, norm_zero, add_zero, mul_zero] at htransfer
  exact htransfer.trans (thm_unit_steps_bounds H U T hT hH hdiff L w
    hlip hw hwidth hU F hF)
end UnitaryProducts.PaperProof
