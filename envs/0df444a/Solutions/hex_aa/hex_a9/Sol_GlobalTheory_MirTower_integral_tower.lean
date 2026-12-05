-- Prove2me | solution 1 for GlobalTheory.MirTower.integral_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:54:03.448372+00:00
-- url     : https://prove2.me/submissions/75b41508-6e02-46bf-bb22-710042af944e

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
import Theorems.hex_ea.hex_0f.Thm_GlobalTheory_MirTower_integral_mul_conj_eq_of_lintegral
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_MirTower_good_comb
import Theorems.hex_68.hex_69.Thm_GlobalTheory_MirTower_good_smul
import Theorems.hex_10.hex_78.Thm_GlobalTheory_MirTower_lintegral_tower
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_68.Thm_GlobalTheory_CuspRep_Generic_whit_add
import Theorems.hex_12.hex_75.Thm_GlobalTheory_CuspRep_Generic_whit_good
import Theorems.hex_99.hex_12.Thm_GlobalTheory_CuspRep_Generic_whit_smul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.MirTower
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
variable [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] (μ : Measure (GA E a)) [SFinite μ] [μ.IsMulLeftInvariant]
namespace GlobalTheory.MirTower
theorem _root_.solution (hψ : StdPsi ψ) {m : ℕ} (hm : m < a ∨ m = 0) {𝓕 𝓕' : Set (GA E a)}
    (h𝓕 : IsFundamentalDomain (ratMirU E a m) 𝓕 μ) (h𝓕' : IsFundamentalDomain (ratMirU E a 0) 𝓕' μ)
    (w : GA E a → ℝ≥0) (hw : Measurable w) (hwΓ : ∀ γ ∈ mirU E a m, ∀ g, w (ratGL E a γ * g) = w g)
    (hwU : ∀ k, 0 < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) g, w (blkU y * g) = w g)
    {f f' : GA E a → ℂ} (hf : Good ψ m f) (hf' : Good ψ m f')
    (h1 : ∫⁻ g in 𝓕, ‖f g‖ₑ ^ 2 * w g ∂μ ≠ ⊤) (h2 : ∫⁻ g in 𝓕, ‖f' g‖ₑ ^ 2 * w g ∂μ ≠ ⊤) :
    IntegrableOn (fun g => f g * conj (f' g) * (w g : ℝ)) 𝓕 μ ∧
      IntegrableOn (fun g => whit ψ m f g * conj (whit ψ m f' g) * (w g : ℝ)) 𝓕' μ ∧
      ∫ g in 𝓕, f g * conj (f' g) * (w g : ℝ) ∂μ = ∫ g in 𝓕', whit ψ m f g * conj (whit ψ m f' g) * (w g : ℝ) ∂μ := by
  refine integral_mul_conj_eq_of_lintegral hf.cont.measurable hf'.cont.measurable
    (GlobalTheory.CuspRep.Generic.whit_good hψ m hm hf).1.cont.measurable
    (GlobalTheory.CuspRep.Generic.whit_good hψ m hm hf').1.cont.measurable hw hw (fun c d => ?_) h1 h2
  rw [lintegral_tower μ hψ hm h𝓕 h𝓕' (fun g => w g) hw.coe_nnreal_ennreal (fun γ hγ g => by rw [hwΓ γ hγ])
      (fun k hk y g => by rw [hwU k hk]) (good_comb hf hf' c d),
    GlobalTheory.CuspRep.Generic.whit_add hψ m hm (good_smul hf c) (good_smul hf' d),
    GlobalTheory.CuspRep.Generic.whit_smul, GlobalTheory.CuspRep.Generic.whit_smul]
end GlobalTheory.MirTower
