-- Prove2me | solution 1 for Formalism.CohomologicalDescent.ShortWeightBounds.weights_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T23:31:27.223923+00:00
-- url     : https://prove2.me/submissions/3fe44b2e-1774-4425-a4f7-0ddc4f40c0f0

import Definitions.hex_51.hex_82.Def_Formalism_PieriBlockIdeals_LatticeInclusionRealSettingAlt
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_59.hex_cd.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DepthNonnegative
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_29.hex_d6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightProdLeadingMinors
import Definitions.hex_52.hex_2e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WorkedExample
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.ShortWeightBounds
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.ShortWeightBounds
theorem _root_.solution (P : Par) {ι : Type} (W : Wts ι) (hW : W.Ok P) (τ : ι) (a b : ℕ)
    (h1 : a < b) (h2 : b < P.Nr) : W.U P τ b < W.U P τ a := by
  have e1 := hW.anti τ a b h1.le h2
  unfold Wts.U UN
  omega
end Formalism.CohomologicalDescent.ShortWeightBounds
