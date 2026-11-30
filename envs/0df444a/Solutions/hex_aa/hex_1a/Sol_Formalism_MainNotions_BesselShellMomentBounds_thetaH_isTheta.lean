-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.thetaH_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:25:02.226762+00:00
-- url     : https://prove2.me/submissions/bd8596a2-1c1c-4b0d-83b4-2dca25ad3b21

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_d8.hex_cf.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1
import Theorems.hex_d0.hex_89.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_herm__24066708235d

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
theorem _root_.solution (k r : ℕ) : Formalism.HermitianLatticeCounting.ExpansionTerms.IsSelfAdjointInvolution (thetaH k r) := by
  constructor
  · intro x
    show WithLp.toLp 2 (Hpk k r *ᵥ (Hpk k r *ᵥ WithLp.ofLp x)) = x
    rw [mulVec_mulVec, Hpk_sq', one_mulVec]
  · intro x y
    have h : (Matrix.toEuclideanLin (Hpk k r)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Hpk_herm' k r)
    exact h x y
end Formalism.MainNotions.BesselShellMomentBounds
