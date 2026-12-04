-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.ncAt_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:22:31.688608+00:00
-- url     : https://prove2.me/submissions/5148b8e2-a3d2-4f28-9a0f-ee261d0b4cf5

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_01.hex_dc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sigW_m_fst
import Theorems.hex_28.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sigW_m_snd
import Theorems.hex_db.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_r_pos
import Theorems.hex_c1.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ka_last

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
theorem _root_.solution (τ : D.what₂.Tau) : ncAt X.ka τ = (X.kl : ℤ) + D.R.t + 1 := by
  have h0 : 0 < (D.R.sigW D.R.m).1 := by
    rw [sigW_m_fst]
    exact r_pos D
  have h1 : ¬ 0 < (D.R.sigW D.R.m).2 := by
    rw [sigW_m_snd]
    omega
  have hn : X.ka.n = D.R.nV := rfl
  unfold ncAt
  rw [dif_pos h0, dif_neg h1,
    X.ka_last τ ⟨(D.R.sigW D.R.m).1 - 1, by omega⟩ (by show (D.R.sigW D.R.m).1 - 1 + 1 = _; omega),
    hn, sigW_m_fst, sigW_m_snd]
  unfold Ranks.nV
  push_cast
  ring
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
