-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.subst_pr_eq_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:05:43.381407+00:00
-- url     : https://prove2.me/submissions/5189185e-f17f-46e1-a109-690ace5060b3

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
theorem _root_.solution (N0 N1 : ℕ) {K : Type} [CommRing K] (f : MvPowerSeries (V1 N0 N1) K) :
    MvPowerSeries.subst (fun w : V1 N0 N1 => (MvPowerSeries.X w.2 : MvPowerSeries (Fin N0 × Fin N1) K)) f =
      MvPowerSeries.rename (prEquiv N0 N1).toEmbedding f := by
  rw [MvPowerSeries.rename_eq_subst]
  rfl
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
