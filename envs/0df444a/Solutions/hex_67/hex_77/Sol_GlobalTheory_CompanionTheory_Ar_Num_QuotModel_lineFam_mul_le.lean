-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.lineFam_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:19.350727+00:00
-- url     : https://prove2.me/submissions/9aaac9be-5014-431d-a342-5a2a8f53a6f3

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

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
    (x : (Σ k, ι k) → Ω) (c : o) (u : Ω) (a : K → ℤ) (s) :
    lineFam o x (algebraMap o Ω c * u) a s ≤ lineFam o x u a s := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r * algebraMap o Ω c, (chartRing o (mseg x) s).mul_mem hr (Subalgebra.algebraMap_mem _ c), by simp; ring⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
