-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.exists_poly_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:51.907423+00:00
-- url     : https://prove2.me/submissions/ee065a53-d880-45ef-a982-7ab4b159f06d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mseg_pt
import Theorems.hex_a8.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chart_cases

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
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {t a : Ω} (ht : t ≠ 0) (ha : a ∈ chartRing o (mseg (pt t)) (fun _ => 1)) :
    ∃ P : Polynomial o, Polynomial.aeval t⁻¹ P = a := by
  have : chartRing o (mseg (pt t)) (fun _ => 1) ≤ (Polynomial.aeval t⁻¹).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    rcases chart_cases s with rfl | rfl
    · exact ⟨Polynomial.X, by simp [mseg_pt]⟩
    · exact ⟨1, by simp [mseg_pt, ht]⟩
  exact this ha
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
