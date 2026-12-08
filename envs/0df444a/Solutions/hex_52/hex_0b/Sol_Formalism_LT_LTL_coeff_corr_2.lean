-- Prove2me | solution 2 for Formalism.LT.LTL.coeff_corr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:31:57.849478+00:00
-- url     : https://prove2.me/submissions/83924094-6196-46a7-b2eb-cca72a260d21

import Definitions.hex_ba.hex_20.Def_Formalism_TorsionNormIteration_LTLemma
import Definitions.hex_34.hex_3e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_InvInt
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_ad.hex_2e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_LTLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.LTL
open Formalism.G Formalism.G.LogCR Formalism.LT.InvIntP
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {ι : Type*}
variable [Fintype ι] [DecidableEq ι]
theorem solution (e e' : PowerSeries K) (π : K) (N : ℕ) (P : MvPowerSeries ι K)
    (d : ι →₀ ℕ) : MvPowerSeries.coeff d (corr e e' π N P) =
      if d.degree = N + 1 then MvPowerSeries.coeff d (Ldef e e' P) / (π - π ^ (N + 1)) else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
