-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.compD_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:12:44.389997+00:00
-- url     : https://prove2.me/submissions/f281924f-19f5-4581-848b-061e4907d8c5

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution {ι : Type} {s : ℕ} (d : ι → ℕ) (H H' : MvPolynomial (ι × Fin s) Kf) :
    compD d (H + H') = compD d H + compD d H' :=
  sumFilt_add (fun mo => ∀ x, multideg mo x = d x) (fun mo => (monomial mo : Kf →ₗ[Kf] _).toAddMonoidHom) H H'
end Formalism.MainNotions.PairMembershipBlocks.T5
