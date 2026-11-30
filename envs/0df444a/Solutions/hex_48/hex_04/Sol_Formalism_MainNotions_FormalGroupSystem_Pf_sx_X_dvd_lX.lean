-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_X_dvd_lX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:14.438885+00:00
-- url     : https://prove2.me/submissions/9909e5df-800f-4403-adbc-5a3728f22ed2

import Definitions.hex_36.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpParamOfEquivZero
import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Theorems.hex_f8.hex_4c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_logF_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {σ : Type} (i : σ) : (MvPowerSeries.X i : MvPowerSeries σ (K0 p)) ∣ sx_lX p i := by
  have hs : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries σ (K0 p)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2 (sx_logF_const p)
  refine ⟨PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ (K0 p)) g, ?_⟩
  unfold sx_lX
  rw [hg, PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
end Formalism.MainNotions.FormalGroupSystem.Pf
