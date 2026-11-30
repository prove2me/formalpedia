-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.im_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:51:37.724871+00:00
-- url     : https://prove2.me/submissions/9ee94e0d-23b8-483b-b796-09a796d09521

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace CS
theorem _root_.solution (δ a b : ℂ) :
    (starRingEnd ℂ (δ * a) * (δ * b)).im = Complex.normSq δ * (starRingEnd ℂ a * b).im := by
  have : starRingEnd ℂ (δ * a) * (δ * b) = (starRingEnd ℂ δ * δ) * (starRingEnd ℂ a * b) := by
    rw [map_mul]; ring
  rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
end CS
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
