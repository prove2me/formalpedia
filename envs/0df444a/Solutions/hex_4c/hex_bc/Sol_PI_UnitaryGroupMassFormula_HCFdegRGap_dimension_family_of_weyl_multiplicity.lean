-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HCFdegRGap.dimension_family_of_weyl_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:35.264349+00:00
-- url     : https://prove2.me/submissions/25c2362f-4ecc-469f-b4e6-0f1af7bd620f

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
import Theorems.hex_9f.hex_54.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_dimension_bound_of_scale_equalities

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HCFdegRGap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice
namespace PI.UnitaryGroupMassFormula.HCFdegRGap
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hW : DiscreteSeriesWeylDimension.WeylForK) (hL : DiscreteSeriesWeylDimension.LowKMultOne) :
    Formalism.MainNotions.flipTwoThree.fam0 Fm Formalism.MainNotions.StandardLattice.SigmaDegreeTwoSidedBoundOfGap := ⟨0, fun x _ _ i => dimension_bound_of_scale_equalities _ (Fm.ties x i).cdScale_tie (Fm.ties x i).dsig_tie hW hL⟩
end PI.UnitaryGroupMassFormula.HCFdegRGap
