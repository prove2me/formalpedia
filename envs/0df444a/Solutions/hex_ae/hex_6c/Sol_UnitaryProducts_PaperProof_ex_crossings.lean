-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_crossings
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:25.59334+00:00
-- url     : https://prove2.me/submissions/c5dc9d24-34ce-4d8c-ad02-41fcff3058d3

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_7b.hex_3e.Thm_UnitaryProducts_PaperProof_crossing_comparison_bound
public import Theorems.hex_e4.hex_58.Thm_UnitaryProducts_PaperProof_crossing_leakage_tendsto_zero
public import Theorems.hex_ea.hex_ce.Thm_UnitaryProducts_PaperProof_crossing_projectors_extend
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (H Hd P : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) {L w : ℝ}
    (hder : HasLipschitzDerivative H Hd L) (hw : w < 2 * π)
    (hwidth : ∀ T : ℕ, 0 < T → HasSampleWidth H T w)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (hcP : ContinuousOn P (Icc (0 : ℝ) 1)) (s₀ : ℝ)
    (hP : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, s ≠ s₀ →
      ∃ μ : ℝ, P s = specProj (hH s hs) {μ})
    (hcontinuous : Tendsto (fun T : ℕ ↦ ‖(1 - P 1) * U T T * P 0‖)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ ‖(1 - P 1) * (unitProduct H T).1 * P 0‖)
      atTop (𝓝 0) := by
  obtain ⟨hd, hlip⟩ := hder
  have hwidth := fun T hT ↦ (hasSampleWidth_iff hH).1 (hwidth T hT)
  have hcH : ContinuousOn H (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hd s hs).continuousWithinAt
  have hprojectors := crossing_projectors_extend H P hH hcH hcP s₀ hP
  let C := cellConstant w * (‖Hd 0‖ + ‖Hd 1‖) +
    (1 / 24 + frameMult w) * L +
    (cellConstant w / 4 + 1 / 64 + 2 * deriv frameMult w) * unitSupNorm Hd ^ 2
  have hcomparison : ∀ᶠ T : ℕ in atTop,
      ‖(1 - P 1) * (unitProduct H T).1 * P 0‖ ≤
        ‖(1 - P 1) * U T T * P 0‖ + (1 / T : ℝ) * C := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
    have hbound := crossing_comparison_bound hT H Hd (U T) P hH hd hlip hw
      (hwidth T hT) (hU T hT)
      (fun s hs ↦ (hprojectors s hs).1) (fun s hs ↦ (hprojectors s hs).2)
    have hleak := hbound.1
    have herror := hbound.2
    change _ ≤ (1 / T : ℝ) * C at herror
    linarith only [hleak, herror]
  have hvanishing : Tendsto (fun T : ℕ ↦ (1 / T : ℝ) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mul_const C
  exact crossing_leakage_tendsto_zero (fun _ ↦ norm_nonneg _)
    hcomparison hcontinuous hvanishing
end UnitaryProducts.PaperProof
