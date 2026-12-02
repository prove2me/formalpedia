-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_correction_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:04.284549+00:00
-- url     : https://prove2.me/submissions/80e8af16-0a74-4e2d-bb50-b802cc30b671

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c4.hex_c4.Thm_UnitaryProducts_PaperProof_gap_coefficients_nonneg
public import Theorems.hex_ab.hex_02.Thm_UnitaryProducts_PaperProof_gap_correction_bound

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
    (hp : 1 < p) (hK : 0 ≤ K) (g cp D e₀ e₁ E S L : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p)
    (hE : ∀ i, 0 ≤ E i ∧ E i ≤ cp i * D i * (e₀ i + e₁ i))
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 2 ^ p * cp i * D i)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ p * 4 ^ p * cp i ^ 2 * D i ^ 2) :
    (fun i ↦ cellConstant 2 * E i + (1 / 24 + frameMult 2) * L i +
      (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) * S i ^ 2) =O[l]
      (fun i ↦ g i ^ (2 - 2 * p)) := by
  have hc₀ := gap_coefficients_nonneg.1
  have hN := gap_coefficients_nonneg.2.1
  have hb := gap_coefficients_nonneg.2.2
  apply Asymptotics.IsBigO.of_bound (gapOrderCoefficient p K)
  filter_upwards [] with i
  have he := (hE i).1
  have hl := (hL i).1
  have hgi := (hg i).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact gap_correction_bound hp hK (hg i).1 (hg i).2 (hcp0 i) (hcp i)
    (hD i).1 (hD i).2 (he₀ i).2 (he₁ i).2 (he₀ i).1 (he₁ i).1
    (hE i).2 (hS i).1 (hS i).2 (hL i).2
end UnitaryProducts.PaperProof
