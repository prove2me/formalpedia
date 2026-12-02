-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitary_products_series_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:25.645656+00:00
-- url     : https://prove2.me/submissions/31f1836b-a6de-43d3-86f2-6a3d803ded78

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_b9.hex_19.Thm_UnitaryProducts_PaperProof_unitary_products_of_arc
public import Theorems.hex_fe.hex_78.Thm_UnitaryProducts_PaperProof_hamiltonian_window_arc
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_f3.hex_a1.Thm_UnitaryProducts_contDiffAt_evol_one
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
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (T : ℕ) (hT : 0 < T)
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    let W := fun s ↦ evol (H s) 1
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
  dsimp only
  have hw0 : 0 ≤ w := by
    simpa only [sub_self, abs_zero] using hwidth 0 (by norm_num) 0 0
  obtain ⟨ha, hwindow, harc⟩ := hamiltonian_window_arc H hH hcH.continuousOn hwidth
  have hcW : ContDiffOn ℝ 2 (fun s ↦ evol (H s) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact ((contDiffAt_evol_one (H s)).restrict_scalars ℝ).comp_contDiffWithinAt s (hcH s hs)
  have hunit : (walk (fun s ↦ evol (H s) 1) 1).1 := by
    intro s hs
    exact Matrix.mem_unitaryGroup_iff'.mp (evol_mem_unitary (hH s hs) 1)
  have hwidthId : 2 * π - (2 * π - w) = w := by ring
  have result := unitary_products_of_arc T hT (fun s ↦ spectralBottom (H s))
    (2 * π - w) (by linarith) (by linarith) (fun s ↦ evol (H s) 1) ha hunit
    (by simpa only [hwidthId] using harc) hcW H hH (fun _ _ ↦ rfl)
    (by simpa only [hwidthId] using hwindow)
  simpa only [hwidthId] using result
end UnitaryProducts.PaperProof
