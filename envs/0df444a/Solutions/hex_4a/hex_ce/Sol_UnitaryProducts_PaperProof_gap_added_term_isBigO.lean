-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_added_term_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:09.238253+00:00
-- url     : https://prove2.me/submissions/4de1f8f6-5b5c-438d-9c91-d940934ffd36

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c4.hex_c4.Thm_UnitaryProducts_PaperProof_gap_coefficients_nonneg
public import Theorems.hex_24.hex_f6.Thm_UnitaryProducts_PaperProof_gap_added_term_bound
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
theorem _root_.solution {ι : Type*} (l : Filter ι) {p K : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (g cp D e₀ e₁ T : ι → ℝ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 2) (hT : ∀ i, 0 < T i)
    (hcp0 : ∀ i, 0 ≤ cp i)
    (hcp : ∀ i, cp i ≤ p * K * g i ^ (1 - p) / (p - 1))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 2)
    (he₀ : ∀ i, 0 ≤ e₀ i ∧ e₀ i ≤ 2 ^ p)
    (he₁ : ∀ i, 0 ≤ e₁ i ∧ e₁ i ≤ 2 ^ p) :
    let c₀ := cellConstant 2
    let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
    (fun i ↦ cp i * D i / T i * (c₀ * (e₀ i + e₁ i) +
      4 ^ p * (p / 24 + p * frameMult 2 + b) * cp i * D i)) =O[l]
      (fun i ↦ g i ^ (2 - 2 * p) / T i) := by
  intro c₀ b
  have hc₀ : 0 ≤ c₀ := gap_coefficients_nonneg.1
  have hb : 0 ≤ b := gap_coefficients_nonneg.2.2
  have hp0 : 0 ≤ p := by linarith
  have hN := gap_coefficients_nonneg.2.1
  apply Asymptotics.IsBigO.of_bound (gapOrderCoefficient p K)
  filter_upwards [] with i
  have hci := hcp0 i
  have hdi := (hD i).1
  have he0i := (he₀ i).1
  have he1i := (he₁ i).1
  have hgi := (hg i).1
  have hti := hT i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using gap_added_term_bound hp hK (hg i).1
    (hg i).2 (hcp0 i) (hcp i) (hD i).1 (hD i).2 (he₀ i).2 (he₁ i).2 (he₀ i).1 (he₁ i).1 (hT i)
end UnitaryProducts.PaperProof
