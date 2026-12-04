-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.exists_span_eq_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:51.811181+00:00
-- url     : https://prove2.me/submissions/daf5e114-8d75-41ff-9a93-c38835f952cd

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
import Theorems.hex_f1.hex_37.Thm_GroundTheory_PAdicHodge_exists_span_pair_eq_map
import Theorems.hex_38.hex_49.Thm_GroundTheory_PAdicHodge_AnnulusRing_exists_isUnit_mul_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
variable {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution (hα : 0 < α) (f g : AnnulusRing K (Set.Icc α β)) :
    ∃ d : K[X], Ideal.span ({f, g} : Set (AnnulusRing K (Set.Icc α β))) =
      Ideal.span {aeval (T : AnnulusRing K (Set.Icc α β)) d} :=
  exists_span_pair_eq_map (aeval (T : AnnulusRing K (Set.Icc α β))).toRingHom
    (fun x hx => exists_isUnit_mul_aeval hα x hx) f g
end GroundTheory.PAdicHodge.AnnulusRing
