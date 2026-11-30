-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cont_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:43.478203+00:00
-- url     : https://prove2.me/submissions/c6766b9b-1723-4842-b26d-b9ae7368b185

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
import Theorems.hex_39.hex_1a.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cont_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (w : ι) (i j : Fin N) : Continuous fun p : G ι N => mt p w i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (cont_val.comp (continuous_apply w)))
end PositivityTheory.KB.MomentRationality.Cz.Pk
