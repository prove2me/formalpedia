-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_ground_indices_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:10.596099+00:00
-- url     : https://prove2.me/submissions/cc1271b9-5f84-417c-a924-d162a1b67be9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_a8.hex_a3.Thm_UnitaryProducts_PaperProof_gapEigen_continuous
public import Theorems.hex_1a.hex_03.Thm_UnitaryProducts_PaperProof_gapEigen_least
public import Theorems.hex_67.hex_12.Thm_UnitaryProducts_PaperProof_gap_zero_iff
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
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
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H₀ H₁ : 𝕄}
    (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian) (Γ : ℝ → ℝ) {g : ℝ}
    (hg : 0 < g) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, IsLeastGap H₀ H₁ h₀ h₁ x (Γ x))
    (hlow : ∀ x ∈ Icc (0 : ℝ) 1, g ≤ Γ x)
    (k : Fin (d + 1)) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    gapEigen H₀ H₁ h₀ h₁ k x = gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x ↔
    gapEigen H₀ H₁ h₀ h₁ k y = gapEigen H₀ H₁ h₀ h₁ (Fin.last d) y := by
  have hcont : ContinuousOn (fun z ↦ gapEigen H₀ H₁ h₀ h₁ k z -
      gapEigen H₀ H₁ h₀ h₁ (Fin.last d) z) (Icc (0 : ℝ) 1) :=
    ((gapEigen_continuous h₀ h₁ k).sub
    (gapEigen_continuous h₀ h₁ (Fin.last d))).continuousOn
  have hsep : ∀ z ∈ Icc (0 : ℝ) 1,
      gapEigen H₀ H₁ h₀ h₁ k z - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) z = 0 ∨
      g ≤ gapEigen H₀ H₁ h₀ h₁ k z - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) z := by
    intro z hz
    rcases (gapEigen_least h₀ h₁ k z).eq_or_lt with heq | hlt
    · exact Or.inl (sub_eq_zero.mpr heq.symm)
    · exact Or.inr ((hlow z hz).trans ((hΓ z hz).2 k hlt))
  simpa only [sub_eq_zero] using gap_zero_iff hg hcont hsep hx hy
end UnitaryProducts.PaperProof
