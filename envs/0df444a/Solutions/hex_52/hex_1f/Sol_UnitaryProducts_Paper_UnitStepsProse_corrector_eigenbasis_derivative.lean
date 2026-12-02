-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.corrector_eigenbasis_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:22.589706+00:00
-- url     : https://prove2.me/submissions/e046a416-a442-4646-ab75-f8ed3e068b9c

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_b0.hex_9a.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_eigenbasis_entry
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄)
    {Z : ℝ → 𝕄} {t : ℝ}
    (hZ : HasDerivAt Z (t • D - I • (Ω * Z t - Z t * Ω)) t) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    let E := ((entryCLM p q).comp
      (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).restrictScalars ℝ
    HasDerivAt (fun s ↦ E (Z s))
      ((t : ℂ) * E D - I * (hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) * E (Z t)) t := by
  intro U E
  let E' := (entryCLM p q).comp (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)
  have hE' (M : 𝕄) : E' M = (star U * M * U) p q := by
    simp only [E', ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply]
    rfl
  have had : E' (adL Ω (Z t)) = (hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) * E' (Z t) := by
    rw [hE', hE']
    simpa only [pow_one] using ad_power_eigenbasis_entry Ω hΩ (Z t) 1 p q
  refine (E.hasFDerivAt.comp_hasDerivAt t hZ).congr_deriv ?_
  change E' (t • D - I • (Ω * Z t - Z t * Ω)) =
    (t : ℂ) * E' D - I * (hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) * E' (Z t)
  rw [← adL_apply, map_sub, E'.map_smul_of_tower, map_smul, had]
  simp only [smul_eq_mul, ← Complex.coe_smul, mul_assoc]
end UnitaryProducts.Paper.UnitStepsProse
