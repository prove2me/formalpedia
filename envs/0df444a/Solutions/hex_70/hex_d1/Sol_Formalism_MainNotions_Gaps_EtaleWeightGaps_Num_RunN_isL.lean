-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.isL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:14:33.238579+00:00
-- url     : https://prove2.me/submissions/14db26b0-a94b-4b87-9330-71e657d203e4

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_cd.hex_cc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_apW_aP
import Theorems.hex_53.hex_6c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_gapZ_apW
import Theorems.hex_d9.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_finM_elim
import Theorems.hex_17.hex_d5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_two_le_TqQ
import Theorems.hex_93.hex_56.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_Tq_posZ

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
theorem _root_.solution : IsL D X.ka X.wL X.T X.nW := by
  refine ⟨rfl, fun τ i => ?_, fun τ i => (finM_elim i).elim⟩
  have hT : (0 : ℤ) < (X.Tq : ℤ) := X.Tq_posZ
  unfold RunN.wL
  rw [gapZ_apW]
  split_ifs with h
  · unfold RunN.ka
    rw [gapZ_apW, if_pos h]
    have e1 := X.two_le_TqQ
    have e : ((X.Tq * X.Q - 2 : ℕ) : ℤ) + 2 = (X.Tq : ℤ) * X.Q := by
      rw [Nat.cast_sub e1]
      push_cast
      ring
    rw [e]
    exact (Int.mul_fdiv_cancel_left _ hT.ne').symm
  · have hl : i.1 + 1 = (D.R.sigW D.R.m).1 := by
      have := i.isLt
      omega
    have hk : X.ka.aP τ i = X.kl := by
      unfold RunN.ka
      have e0 : (D.R.sigW D.R.m).1 - 1 - i.1 = 0 := by omega
      rw [apW_aP, e0, zero_mul, add_zero]
    rw [hk]
    have e : (X.kl : ℤ) - ((WeightFamilies.dimY D D.R.m : ℤ) + 2) * X.nW - 2 * D.R.r = (X.Tq : ℤ) * X.Q0 := by
      unfold RunN.kl Dm
      push_cast
      ring
    rw [e]
    exact (Int.mul_fdiv_cancel_left _ hT.ne').symm
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
