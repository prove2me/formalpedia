-- Prove2me | solution 1 for PI.family_constants_low_k_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:14:29.086488+00:00
-- url     : https://prove2.me/submissions/f740fcc7-efb6-4480-814e-f81574f9ba55

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Theorems.hex_64.hex_2f.Thm_Formalism_MainNotions_StandardLattice_weylForK_holds
import Theorems.hex_4c.hex_bc.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_dimension_family_of_weyl_multiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI
namespace PI
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hL : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) :
    Formalism.MainNotions.flipTwoThree.fam0 Fm Formalism.MainNotions.StandardLattice.SigmaDegreeTwoSidedBoundOfGap :=
  PI.UnitaryGroupMassFormula.HCFdegRGap.dimension_family_of_weyl_multiplicity Fm Formalism.MainNotions.StandardLattice.weylForK_holds hL
end PI
