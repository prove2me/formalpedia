-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.lenBase_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:00:45.408046+00:00
-- url     : https://prove2.me/submissions/7abef77c-ce92-40f4-931c-402c322d8715

import Definitions.hex_df.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthBaseT0
import Definitions.hex_bd.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthPoleInLift
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
import Theorems.hex_00.hex_db.Thm_length_base_t0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {D : D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} :
    ∀ (j : ℕ) (X : PJ D B P j) (ka wL wF : Formalism.MainNotions.WeightFamilies.Wt D j), LenBase (X := X) (ka := ka) (wL := wL) (wF := wF) :=
  fun _ _ _ _ _ => length_base_t0
end Formalism.MainNotions.Gaps.EtaleWeightGaps
