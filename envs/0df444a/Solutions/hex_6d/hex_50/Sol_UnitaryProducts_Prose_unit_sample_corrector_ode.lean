-- Prove2me | solution 1 for UnitaryProducts.Prose.unit_sample_corrector_ode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:00.895486+00:00
-- url     : https://prove2.me/submissions/fb57a1cd-3a6a-401a-bfd5-063f2cbd58e7

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_67.hex_e5.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_ode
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
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {j : ℤ}
    (hj : 0 ≤ j ∧ j ≤ (T : ℤ)) (τ : ℝ) :
    let Y := PaperProof.allSampleCorrectorFamily T T H Hd hH j
    HasDerivAt Y
      (τ • ((1 / T : ℝ) • Hd ((j : ℝ) / T)) -
        I • (H ((j : ℝ) / T) * Y τ - Y τ * H ((j : ℝ) / T))) τ := by
  have hTR : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hscale : (T : ℝ) / (T : ℝ) ^ 2 = 1 / T := by field_simp
  simpa only [div_self hTR, one_smul, hscale] using
    PaperProof.allSampleCorrectorFamily_ode T T H Hd hH hj τ
end UnitaryProducts.Prose
