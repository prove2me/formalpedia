-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_lineFam_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:09.813036+00:00
-- url     : https://prove2.me/submissions/34a05c74-11cd-41c6-b8b6-4d1a782ff49a

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_17.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLine_lineFam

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
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (x : (Σ k, ι k) → Ω) (u : Ω) : IsLatFamily o x (lineFam o x u 0) := by
  refine ⟨fun s hs a ha v hv => ?_, fun s t hs ht v hv => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := (isLine_lineFam x u 0 s hs v).1 hv
    exact (isLine_lineFam x u 0 s hs _).2 ⟨_, mul_mem ha hr, by rw [smul_eq_mul, mul_assoc]⟩
  · obtain ⟨r, hr, rfl⟩ := (isLine_lineFam x u 0 s hs v).1 hv
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_chartRing (mseg x) s t hs hr
    exact ⟨m, (isLine_lineFam x u 0 t ht _).2 ⟨_, hm, by simp [chartMon, mul_assoc]⟩⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
