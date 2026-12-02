-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_correction_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:04.723297+00:00
-- url     : https://prove2.me/submissions/d01a97ad-17e1-4d98-9480-5cf4e4dc1773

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
theorem _root_.solution {p K g cp D e₀ e₁ E S L : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hg : 0 < g) (hg2 : g ≤ 2)
    (hcp0 : 0 ≤ cp) (hcp : cp ≤ p * K * g ^ (1 - p) / (p - 1))
    (hD0 : 0 ≤ D) (hD : D ≤ 2) (he₀ : e₀ ≤ 2 ^ p) (he₁ : e₁ ≤ 2 ^ p)
    (he0 : 0 ≤ e₀) (he1 : 0 ≤ e₁)
    (hE : E ≤ cp * D * (e₀ + e₁))
    (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ p * cp * D)
    (hL : L ≤ p * 4 ^ p * cp ^ 2 * D ^ 2) :
    cellConstant 2 * E + (1 / 24 + frameMult 2) * L +
      (cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2) * S ^ 2 ≤
      gapOrderCoefficient p K * g ^ (2 - 2 * p) := by
  let c₀ := cellConstant 2
  let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
  have hc₀ : 0 ≤ c₀ := gap_coefficients_nonneg.1
  have hN := gap_coefficients_nonneg.2.1
  have hb : 0 ≤ b := gap_coefficients_nonneg.2.2
  have hsquare := pow_le_pow_left₀ hS0 hS 2
  have hfour : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hscalar := gap_added_term_bound hp hK hg hg2 hcp0 hcp hD0 hD he₀ he₁ he0 he1
    (T := 1) (by norm_num)
  simp only [div_one] at hscalar
  calc
    _ ≤ c₀ * (cp * D * (e₀ + e₁)) +
        (1 / 24 + frameMult 2) * (p * 4 ^ p * cp ^ 2 * D ^ 2) +
        b * (2 ^ p * cp * D) ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE hc₀)
        (mul_le_mul_of_nonneg_left hL (by positivity)))
        (mul_le_mul_of_nonneg_left hsquare hb)
    _ = cp * D * (c₀ * (e₀ + e₁) +
        4 ^ p * (p / 24 + p * frameMult 2 + b) * cp * D) := by rw [hfour]; ring
    _ ≤ _ := hscalar
end UnitaryProducts.PaperProof
