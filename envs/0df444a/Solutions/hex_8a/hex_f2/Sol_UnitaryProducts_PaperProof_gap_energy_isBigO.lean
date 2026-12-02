-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_energy_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:02.915306+00:00
-- url     : https://prove2.me/submissions/5b407c18-c3ac-4560-9db8-af9abf18fbee

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_53.hex_55.Thm_UnitaryProducts_PaperProof_gap_correction_isBigO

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
theorem _root_.solution {ι : Type*} (l : Filter ι) {p K : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (H : ι → ℝ → 𝕄)
    (g cp D e₀ e₁ L : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p)
    (hE : ∀ i, ‖derivWithin (H i) (Icc (0 : ℝ) 1) 0‖ +
      ‖derivWithin (H i) (Icc (0 : ℝ) 1) 1‖ ≤ cp i * D i * (e₀ i + e₁ i))
    (hS : ∀ i, 0 ≤ unitSupNorm (derivWithin (H i) (Icc (0 : ℝ) 1)) ∧
      unitSupNorm (derivWithin (H i) (Icc (0 : ℝ) 1)) ≤ 2 ^ p * cp i * D i)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ p * 4 ^ p * cp i ^ 2 * D i ^ 2) :
    (fun i ↦ hamiltonianEnergy 2 (L i) (H i)) =O[l]
      (fun i ↦ g i ^ (2 - 2 * p)) := by
  exact gap_correction_isBigO l hp hK g cp D e₀ e₁
    (fun i ↦ ‖derivWithin (H i) (Icc (0 : ℝ) 1) 0‖ +
      ‖derivWithin (H i) (Icc (0 : ℝ) 1) 1‖)
    (fun i ↦ unitSupNorm (derivWithin (H i) (Icc (0 : ℝ) 1))) L
    hg hcp0 hcp hD he₀ he₁ (fun i ↦ ⟨by positivity, hE i⟩) hS hL
end UnitaryProducts.PaperProof
