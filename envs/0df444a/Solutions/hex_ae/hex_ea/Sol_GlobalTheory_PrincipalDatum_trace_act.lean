-- Prove2me | solution 1 for GlobalTheory.PrincipalDatum.trace_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:13.373022+00:00
-- url     : https://prove2.me/submissions/c66cc600-76cf-4858-889b-a97b24ec320e

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
variable {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
namespace GlobalTheory.PrincipalDatum
theorem _root_.solution (ψ : M →ₗ[𝓞 E] 𝓞 E) (hψ : Function.Injective ψ)
    (hr : Module.finrank ℤ M = Module.finrank ℤ (𝓞 E)) (a : 𝓞 E) :
    LinearMap.trace ℝ _ (act M a) = (Algebra.trace ℤ (𝓞 E) a : ℤ) := by
  haveI : Module.Finite ℤ M := Module.Finite.of_injective (ψ.restrictScalars ℤ) hψ
  haveI : Module.IsTorsionFree ℤ M := Function.Injective.moduleIsTorsionFree (ψ.restrictScalars ℤ) hψ (by simp)
  have hi : Function.Injective ((ψ.restrictScalars ℤ).baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hψ
  let e := LinearMap.linearEquivOfInjective _ hi (by rw [Module.finrank_baseChange, Module.finrank_baseChange, hr])
  have h : act M a = e.symm.conj ((Algebra.lmul ℤ (𝓞 E) a).baseChange ℝ) := by
    ext x
    apply e.injective
    simp [e, LinearEquiv.conj_apply]
  rw [h, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl
end GlobalTheory.PrincipalDatum
