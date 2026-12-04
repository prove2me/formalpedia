-- Prove2me | solution 1 for GlobalTheory.CompRed.proj_typeSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:54:10.760933+00:00
-- url     : https://prove2.me/submissions/3cf91b24-5115-4b0a-845c-3394d33a2471

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_TypeOrthogonality_proj_unique
import Theorems.hex_4d.hex_e0.Thm_GlobalTheory_TypeOrthogonality_rt_rt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W}
variable {B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ}
namespace GlobalTheory.CompRed
theorem _root_.solution (hB : GlobalTheory.TypeOrthogonality.Good ρ B) {J : Subgroup (GAf L n)} {χ : J →* ℂˣ}
    {U : Submodule ℂ (GAf L n → W)} (hU : NG.IsSubrep ρ U) {x p : GAf L n → W} (hx : x ∈ NG.TypeSp ρ J χ)
    (hp : p ∈ U) (hxp : ∀ w ∈ U, B (x - p) w = 0) : p ∈ NG.TypeSp ρ J χ := by
  refine ⟨hU.le hp, fun κ => ?_⟩
  set c : ℂ := ((χ κ : ℂˣ) : ℂ)
  have hxc : NG.rt L n (κ : GAf L n) x = c • x := hx.2 κ
  have hxA : x - p ∈ NG.AFall L n ρ := (NG.AFall L n ρ).sub_mem hx.1 (hU.le hp)
  refine GlobalTheory.TypeOrthogonality.proj_unique hB hU.le (hU.stable _ p hp) (U.smul_mem c hp) (u := NG.rt L n (κ : GAf L n) x)
    (fun w hw => ?_) (fun w hw => ?_)
  · have hw' : NG.rt L n (κ : GAf L n)⁻¹ w ∈ U := hU.stable _ w hw
    rw [← map_sub, ← GlobalTheory.TypeOrthogonality.rt_rt_inv (κ : GAf L n) w, (hB _ hxA _ (hU.le hw')).2.2]
    exact hxp _ hw'
  · rw [hxc, ← smul_sub, map_smulₛₗ, LinearMap.smul_apply, hxp w hw, smul_zero]
end GlobalTheory.CompRed
