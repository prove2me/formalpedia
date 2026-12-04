-- Prove2me | solution 1 for Formalism.MainNotions.GappedMultiplicityBounds.theorem_three_rows_family_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:11:18.91849+00:00
-- url     : https://prove2.me/submissions/0b939dec-6d9e-4f0e-8612-69f77f69f064

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Theorems.hex_23.hex_0f.Thm_Formalism_MainNotions_GappedMultiplicityBounds_theorem_three_rows_of_real_place
import Theorems.hex_d0.hex_0d.Thm_Formalism_MainNotions_BesselDiscreteSeries_lowest_K_type_mult_one_of_gaps
import Theorems.hex_88.hex_1f.Thm_weylForK_closed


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
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap
namespace Formalism.MainNotions.GappedMultiplicityBounds
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : StandardLattice.FamilySigmaDegreeTwoSidedBound Fm := by
  intro x i
  exact theorem_three_rows_of_real_place (Fm.D x i) (Fm.ties x i).cdScale_tie (Fm.ties x i).dsig_tie
    weylForK_closed Formalism.MainNotions.BesselDiscreteSeries.lowest_K_type_mult_one_of_gaps
end Formalism.MainNotions.GappedMultiplicityBounds
