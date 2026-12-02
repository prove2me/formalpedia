-- Prove2me | solution 1 for UnitaryProducts.Paper.roundedEvolution_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:47.858983+00:00
-- url     : https://prove2.me/submissions/28fbc9d6-15c1-4ea6-a902-024636e6f6fb

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_46.hex_be.Thm_UnitaryProducts_Paper_roundedEvolution_spec
public import Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) :
    roundedEvolution H T T = UnitaryProducts.evol (H 1) (1 / 2) *
      (unitProduct H T).1 * UnitaryProducts.evol (H 0) (-(1 / 2)) := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h := regulated_evolution_rounded.2 H hH T T ht hT
    (roundedEvolution H T) (by
      simpa only [sample, clock, mul_div_assoc] using roundedEvolution_spec hT hH)
  have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
  simpa only [hhalf, div_self ht.ne', one_smul] using h
end UnitaryProducts.Paper
