-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.alf_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:52.675628+00:00
-- url     : https://prove2.me/submissions/6a27bafc-81d6-46eb-9fc4-ca1b6ff8bed2

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (i : ℕ) : 0 < alf D i := by
  have h : 0 < D.host.rdE := by
    unfold Formalism.BasicNotions.Host.rdE
    apply Real.rpow_pos_of_pos
    rw [abs_pos]
    exact_mod_cast NumberField.discr_ne_zero D.host.E
  unfold alf
  exact zpow_pos h _
end Formalism.MainNotions.BesselShellMomentBounds
