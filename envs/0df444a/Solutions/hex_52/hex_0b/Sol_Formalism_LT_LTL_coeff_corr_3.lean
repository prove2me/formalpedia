-- Prove2me | solution 3 for Formalism.LT.LTL.coeff_corr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:14:18.656192+00:00
-- url     : https://prove2.me/submissions/6520a006-7219-4078-a9f1-17d44aa660cd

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MvPowerSeries.coeff; try unfold corr; try unfold d.degree; first | rfl | omega | ring | norm_num | simp_all | grind)
