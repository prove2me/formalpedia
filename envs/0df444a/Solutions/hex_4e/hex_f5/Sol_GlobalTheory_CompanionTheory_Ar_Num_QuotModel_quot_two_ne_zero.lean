-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quot_two_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:01:03.871336+00:00
-- url     : https://prove2.me/submissions/37e1ada0-a40c-4cbd-892a-bef695893f3d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_60.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_not_quotEquiv_zero
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_transc_genT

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
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution (B : (Unit → Fin 2) → AddSubgroup (FractionRing ℤ[X])) :
    ¬ QuotEquiv ℤ (pt genT) (lineFam ℤ (pt genT) 1 0)
      (lineFam ℤ (pt genT) (algebraMap ℤ _ 2 * 1) 0) B B :=
  not_quotEquiv_zero (by decide) (transcendental_iff_injective.1 transc_genT) B
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
