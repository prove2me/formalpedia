-- Prove2me | solution 1 for GlobalTheory.T.locally_free_of_short_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:26:50.721664+00:00
-- url     : https://prove2.me/submissions/0a2143fb-c773-43a4-beb8-a344d56a0328

import Mathlib
import Definitions.hex_88.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfShortExact
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_f1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfShortExactStatement
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {E E₁ E₂ : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E₁] [Module Ω E₁] [AddCommGroup E₂] [Module Ω E₂] (i : E₁ →ₗ[Ω] E) (q : E →ₗ[Ω] E₂), Function.Injective i → Function.Surjective q → LinearMap.range i = LinearMap.ker q → ∀ (L : AddSubgroup E) (r₁ r₂ : ℕ), LocFree R (r₁ + r₂) L → LocFree R r₂ (L.map q.toAddMonoidHom) → LocFree R r₁ (L.comap i.toAddMonoidHom) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel.main | exact GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel.main <;> assumption)
end _root_.GlobalTheory.T
