-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.prod_X_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:40.407104+00:00
-- url     : https://prove2.me/submissions/fd85d8dd-4b13-4cb8-9cba-222d1bc0fa34

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_43.hex_a0.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_prod_X_pow_monomial
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution {σ τ K : Type} [Field K] [DecidableEq τ] (r : σ ≃ τ) (d : σ →₀ ℕ) :
    (d.prod fun w k => (MvPowerSeries.X (r w) : MvPowerSeries τ K) ^ k) =
      MvPowerSeries.monomial (Finsupp.equivMapDomain r d) 1 := by
  rw [← prod_X_pow_monomial, Finsupp.prod_equivMapDomain]
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
