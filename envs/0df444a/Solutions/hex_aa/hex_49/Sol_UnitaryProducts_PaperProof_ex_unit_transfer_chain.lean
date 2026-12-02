-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_unit_transfer_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:36.89044+00:00
-- url     : https://prove2.me/submissions/ac8977db-94e8-472e-893b-7b9d859c7fe2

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
public import Theorems.hex_38.hex_4d.Thm_UnitaryProducts_PaperProof_bit_transfer_series_bound
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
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
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (w : ℝ)
   (hw : w < 2 * π)
   (H U : ℝ → 𝕄)
   (T k : ℕ)
   (hT1 : 0 < T)
    (hH : IsTimeDepHamiltonian H)
   (hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1))
    (h : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ h * |t - s|)
    (hdiff : ∀ j : ℕ, ∀ hjT : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hjT)).eigenvalues p -
        (hH _ (walkCubic_sample hjT)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (P Q : 𝕄)
   (hP : IsStarProjection P)
   (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0))
   (hQc : Commute Q (H 1))
    (C : NNReal) (δ : ℝ)
   (hδ : 0 < δ)
   (hcont : ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T) :
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    let W := (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1
    let Z := evol (H 1) (1 / 2) * W * evol (H 0) (-(1 / 2))
    let V_T := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    2 * ((C : ℝ) + hamiltonianEnergy w h H) / δ ≤ T →
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
      (‖(1 - Q) * W * P‖ ≤ (C : ℝ) / T + ‖Z - U T‖) ∧
      ((C : ℝ) / T + ‖Z - U T‖ ≤
        (C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖) ∧
      ((C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖ ≤
        ((C : ℝ) + hamiltonianEnergy w h H) / T + T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹)) ∧
      (((C : ℝ) + hamiltonianEnergy w h H) / T +
        T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤ δ / 2 + δ / 2) ∧
      δ / 2 + δ / 2 = δ := by
  have hw0 : 0 ≤ w := by
    simpa using hdiff 0 (Nat.zero_le T) (0 : Fin d) 0
  dsimp only
  unfold hamiltonianEnergy
  rw [paperFrameMult_eq_series hw0 hw, paperFrameMult_deriv_eq_series hw0 hw]
  have h := bit_transfer_series_bound w hw H U T k hT1 hH hc h hlip hdiff hU
    P Q hP hQ hPc hQc C δ hδ hcont
  dsimp only at h
  rw [(paper_series_eq hw0 hw).1] at h
  have ht : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT1).ne'
  simpa only [← mul_assoc, mul_one_div_cancel ht, one_mul] using h
end UnitaryProducts.PaperProof
