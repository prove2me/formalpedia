-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitary_products_of_arc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:25.075749+00:00
-- url     : https://prove2.me/submissions/487da1ff-f8f1-4133-8c85-20b1dd43f1ab

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_72.hex_42.Thm_UnitaryProducts_PaperProof_cellConstant_walk_endpoint_equivalent
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_88.hex_1f.Thm_UnitaryProducts_PaperProof_unified_products_walk
public import Theorems.hex_e2.hex_e5.Thm_UnitaryProducts_PaperProof_walk_leading_equivalents
public import Theorems.hex_2e.hex_98.Thm_UnitaryProducts_PaperProof_walk_uniform_coefficient_equivalents
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 1200000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (T : ℕ) (hT : 0 < T) :
    ∀ (a : ℝ → ℝ) (θ : ℝ)
    (_hθ : 0 < θ) (_hθmax : θ ≤ 2 * π) (W : ℝ → 𝕄)
    (_ha : ContinuousOn a (Icc (0 : ℝ) 1)) (_hunit : (walk W 1).1)
    (_harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ α ∈ Icc (a s) (a s + (2 * π - θ)), z = Complex.exp (-I * (α : ℂ)))
    (_hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (_hlog : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (_hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - θ))),
    let w : ℝ := 2 * π - θ
    let Wd := derivWithin W (Icc (0 : ℝ) 1)
    let Wdd := derivWithin Wd (Icc (0 : ℝ) 1)
    let c₀ : ℝ := cellConstant w
    let κ : ℝ := if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
    let c₂ : ℝ := (1 / 24 + frameBound w) / Real.cos (w / 4) ^ 2 +
      (c₀ / 4 + 1 / 64) * κ ^ 2 + 2 * frameLip w * κ +
      (frameBound w - frameBound 0) * κ ^ 2
    (∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        let V := evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2))
        ‖V - U T‖ ≤
          (1 / T) * (c₀ * κ * (‖Wd 0‖ + ‖Wd 1‖) +
            (1 / 24 + frameBound w) * κ * unitSupNorm Wdd + c₂ * unitSupNorm Wd ^ 2)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ cellConstant (2 * π - δ) * walkLogSlope (2 * π - δ)) (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ (1 / 24 + frameBound (2 * π - δ)) * walkLogSlope (2 * π - δ))
      (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun δ ↦ walk_square (2 * π - δ))
      (fun δ ↦ (8 / π + 5 * π / 2 + 2) / δ ^ 3) := by
  intro a θ hθ hθmax W ha hunit harc hc H hH hlog hwindow
  have hw0 : 0 ≤ 2 * π - θ := sub_nonneg.mpr hθmax
  have hw : 2 * π - θ < 2 * π := by linarith
  refine ⟨?_, cellConstant_walk_endpoint_equivalent,
    walk_uniform_coefficient_equivalents.2.1,
    walk_leading_equivalents.1.trans walk_leading_equivalents.2⟩
  intro U hU
  have hwalk := unified_products_walk hT a hw W ha hunit harc hc H hH hlog hwindow U hU
  simp only [walk_square, uniform_c1, uniform_c0, cellConstant_eq_frameBound hw0 hw,
    walkLogSlope_closed hw0 hw] at hwalk ⊢
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hwalk
end UnitaryProducts.PaperProof
