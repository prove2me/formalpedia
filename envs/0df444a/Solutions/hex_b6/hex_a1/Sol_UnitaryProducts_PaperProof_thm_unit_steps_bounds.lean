-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_unit_steps_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:28.425417+00:00
-- url     : https://prove2.me/submissions/4f6a2f31-e414-46d4-a85e-fe658339e444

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
public import Theorems.hex_55.hex_e8.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_eq_of_hasDerivWithinAt
public import Theorems.hex_74.hex_c2.Thm_UnitaryProducts_PaperProof_thm_jumps
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
public import Theorems.hex_ac.hex_5c.Thm_UnitaryProducts_PaperProof_uniform_phase_error_norm
public import Theorems.hex_db.hex_26.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_comparison
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_c0.hex_31.Thm_UnitaryProducts_Paper_roundedEvolution_eqOn
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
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
set_option maxHeartbeats 800000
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
    (F : ℝ → ℝ) (hF : ∀ x, F (-x) = -F x) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let c₀ := Nf w - Nf (w / 2) / 2
    let c₁ := c₀ / 4 + 1 / 64
    let Hd := derivWithin H (Icc (0 : ℝ) 1)
    let A := fun s ↦ scalarEntryMap F (H s)
    ‖evol (H 1) (1 / 2) * (unitProduct A T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
      (∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖) +
      (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * L +
        (c₁ + (2 * frameLip w)) * unitSupNorm Hd ^ 2) := by
  intro Nf c₀ c₁ Hd A
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw₀ : 0 ≤ w := by simpa using hwidth 0 (Nat.zero_le T) (0 : Fin d) (0 : Fin d)
  obtain ⟨V, hV, heV⟩ := exists_rounded_evolution ht hT H hH
  have hcell := thm_jumps hT H Hd hH
    ⟨fun s hs ↦ (hdiff s hs).hasDerivWithinAt, hlip⟩ hw ((hasSampleWidth_iff hH).2 hwidth)
  rw [← roundedEvolution_eqOn hT hH hV (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩),
    ← evolution_eqOn ht hH (UnitaryProducts.Prose.regulated_of_continuousOn hdiff.continuousOn) hU
      (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩)] at hcell
  rw [hamiltonianEnergy_eq_of_hasDerivWithinAt w L H Hd (fun s hs ↦ (hdiff s hs).hasDerivWithinAt),
    div_eq_mul_one_div, mul_comm _ (1 / (T : ℝ))] at hcell
  rw [cellConstant_eq_frameBound hw₀ hw, paperFrameMult_eq_series hw₀ hw,
    paperFrameMult_deriv_eq_series hw₀ hw] at hcell
  obtain ⟨hN, _⟩ := paper_series_eq hw₀ hw
  have hNhalf := (paper_series_eq (by linarith : 0 ≤ w / 2)
    (by linarith [pi_pos] : w / 2 < 2 * π)).1
  have hexact : ‖evol (H 1) (1 / 2) * (unitProduct H T).1 *
      evol (H 0) (-(1 / 2)) - U T‖ ≤
      (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * L +
        (c₁ + (2 * frameLip w)) * unitSupNorm Hd ^ 2) := by
    have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
    simpa only [heV, div_self ht.ne', one_smul, hhalf, c₀, c₁, Nf, hN, hNhalf]
      using hcell
  have htrunc := unitProduct_truncation_comparison
    (B := (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * L +
      (c₁ + (2 * frameLip w)) * unitSupNorm Hd ^ 2)) T hH
    (fun s hs ↦ scalarEntryMap_isHermitian F hF (hH s hs)) (U T)
    (by
      rw [uniform_phase_error_norm _ _ _ _ (hH 0 (by norm_num)) (hH 1 (by norm_num))]
      exact hexact)
  simpa only [add_comm] using htrunc
end UnitaryProducts.PaperProof
