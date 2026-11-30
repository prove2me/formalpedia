-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.tinv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:12.927005+00:00
-- url     : https://prove2.me/submissions/48a1c9d8-5eee-473d-95e1-61621fed890a

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mseg_pt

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
theorem _root_.solution (t : Ω) : t⁻¹ ∈ chartRing o (mseg (pt t)) (fun _ => 1) := by
  simpa [mseg_pt] using div_mem_chartRing (o := o) (mseg (pt t)) (fun _ => 1) (fun _ => 0)
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
