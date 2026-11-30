-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.coeff_subst_CX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:47:11.735002+00:00
-- url     : https://prove2.me/submissions/62a811e5-2c2c-445a-a857-e507582da6ad

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution {σ : Type} [Finite σ] {K : Type} [CommRing K] (ep : K) (f : MvPowerSeries σ K)
    (κ : σ →₀ ℕ) :
    MvPowerSeries.coeff κ (MvPowerSeries.subst
      (fun v => MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries σ K)) f) =
      ep ^ κ.degree * MvPowerSeries.coeff κ f := by
  have : (fun v => MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries σ K)) =
      ((fun _ : σ => ep) : σ → K) • (MvPowerSeries.X : σ → MvPowerSeries σ K) := by
    funext v
    rw [Pi.smul_apply', MvPowerSeries.smul_eq_C_mul]
  rw [this, ← MvPowerSeries.rescale_eq_subst, MvPowerSeries.coeff_rescale]
  congr 1
  exact Finset.prod_pow_eq_pow_sum _ _ _
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
