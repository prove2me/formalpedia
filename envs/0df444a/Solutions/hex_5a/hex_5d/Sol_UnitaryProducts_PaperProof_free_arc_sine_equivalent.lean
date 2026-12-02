-- Prove2me | solution 1 for UnitaryProducts.PaperProof.free_arc_sine_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:26.73417+00:00
-- url     : https://prove2.me/submissions/975e2388-6405-4d73-8140-52c671e672fc

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_85.hex_16.Thm_UnitaryProducts_Prose_free_arc_reflections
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
theorem _root_.solution :
    (∀ θ : ℝ, Real.sin ((2 * π - θ) / 2) = Real.sin (θ / 2)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ : ℝ ↦ Real.sin (θ / 2)) (fun θ ↦ θ / 2) := by
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨fun θ ↦ (UnitaryProducts.Prose.free_arc_reflections θ).1, ?_⟩
  have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const 2
  simpa only [Function.comp_def, id_eq] using
    Real.isEquivalent_sin.comp_tendsto hhalf
end UnitaryProducts.PaperProof
