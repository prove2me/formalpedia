-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.gapM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:02:43.514349+00:00
-- url     : https://prove2.me/submissions/d1d38dd6-4eea-4a8d-a648-669a0431b3e4

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_d9.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_finM_elim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
variable (X : RunN D)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
theorem _root_.solution (τ : D.what₂.Tau) (i : Fin (D.R.sigW D.R.m).2) (_h : i.1 + 1 < (D.R.sigW D.R.m).2) :
    ((Tp D D.R.m X.T * (Tp D D.R.m X.T + 2 * D.R.r) : ℕ) : ℤ) ≤ gapZ (X.ka.aM τ) i + 2 := (finM_elim i).elim
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
