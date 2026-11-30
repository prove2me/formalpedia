-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_quotEquiv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:18.434629+00:00
-- url     : https://prove2.me/submissions/fe93e348-9b7e-41c8-a86d-fee6481cc7da

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_ad.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_le_of_quotEquiv_zero
import Theorems.hex_17.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLine_lineFam
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mseg_pt
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_exists_poly_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {ϖ : o} (hϖ : ¬ IsUnit ϖ) {t : Ω}
    (ht : Function.Injective (aeval (R := o) t)) (B : (Unit → Fin 2) → AddSubgroup Ω) :
    ¬ QuotEquiv o (pt t) (lineFam o (pt t) 1 0) (lineFam o (pt t) (algebraMap o Ω ϖ * 1) 0) B B := by
  intro h
  have n0 : mseg (pt t) (fun _ => 0) ≠ 0 := by simp [mseg_pt]
  obtain ⟨r, hr, e⟩ := le_of_quotEquiv_zero h n0
    ((isLine_lineFam (pt t) 1 0 _ n0 1).2 ⟨1, one_mem _, by simp [chartMon]⟩)
  obtain ⟨P, rfl⟩ := exists_poly_zero hr
  have : C ϖ * P = 1 := ht (by simpa [chartMon, mul_comm] using e)
  exact hϖ (isUnit_C.1 (IsUnit.of_mul_eq_one _ this))
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
