-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.PI_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:22.053739+00:00
-- url     : https://prove2.me/submissions/77c8eab6-77f4-483a-8e77-04536849f94d

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Theorems.hex_81.hex_72.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_PI_wh
import Theorems.hex_4c.hex_9c.Thm_Formalism_L2_G_Pend_sum_colHt
import Theorems.hex_ee.hex_97.Thm_Formalism_L2_G_Pend_wt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ)
namespace Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
theorem _root_.solution (I : X.ColCh j) (i0 : X.Pl → ℕ) (n : X.ZA j →₀ ℕ) (hn : coeff n (X.PI j I i0) ≠ 0) : GoodDeg X j n := by
  intro v s
  rw [← wt_eq, PI_wh X j I i0 v s hn, Finset.sum_range]
  exact sum_colHt X v j s
end Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
