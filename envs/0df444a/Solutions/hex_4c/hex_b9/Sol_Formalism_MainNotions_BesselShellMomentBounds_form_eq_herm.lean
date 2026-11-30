-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.form_eq_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:25:02.244481+00:00
-- url     : https://prove2.me/submissions/9cfd3579-e859-486d-9b4b-7f29660982fa

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_d0.hex_89.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d
import Theorems.hex_4b.hex_0a.Thm_Formalism_QuantumDeterminants_ggHerm_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
local notation "NN" => 2 * r + k + 1
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (k r : ℕ) (u v : Fin (2 * r + k + 1) → ℂ) :
    Formalism.HermitianLatticeCounting.ExpansionTerms.majorantHermitianForm (thetaH k r) (WithLp.toLp 2 u) (WithLp.toLp 2 v) = herm (Hpk k r) u v := by
  show inner ℂ (WithLp.toLp 2 (Hpk k r *ᵥ v) : EuclideanSpace ℂ (Fin (2 * r + k + 1))) (WithLp.toLp 2 u) = _
  rw [EuclideanSpace.inner_toLp_toLp, ggHerm_swap _ (Hpk_herm' k r), herm, star_dotProduct, star_star, dotProduct_comm]
end Formalism.MainNotions.BesselShellMomentBounds
