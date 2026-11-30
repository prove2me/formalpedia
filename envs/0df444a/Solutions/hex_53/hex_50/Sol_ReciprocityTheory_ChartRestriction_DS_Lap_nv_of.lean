-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.nv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:57:17.871223+00:00
-- url     : https://prove2.me/submissions/556f26bf-fef2-4e8d-a3cf-a88063f11579

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
import Definitions.hex_f5.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapStep
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_3b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ParitySignEqGapSign
import Theorems.hex_a7.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_transport_of
import Theorems.hex_16.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gapLap_stepGap
import Theorems.hex_49.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_parEps_pOf
import Theorems.hex_50.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_parEps_qOf
import Theorems.hex_12.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_walkStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (hI : Base.StepIBaseStatement) (hS : StepStatement) (hIS : S0.IntSStatement)
    (hDD : DecDerivStatement) : NVStatement := by
  intro k r u v b h hk hHC hIL hHalf hLow hGap
  have hp := parEps_pOf k r hk
  have hq := parEps_qOf k r hk
  have hSG : StepGap (parEps k r) r h := by
    have := gapLap_stepGap _ (parEps k r) (parLam k r v b) h (by rw [hp]; omega) (by rw [hq]; omega) hGap
    rwa [hq, Nat.add_sub_cancel] at this
  obtain ⟨t₀, ht⟩ := hI k r u v b hk hHC hIL hHalf
  exact TransportInt.transport_of hIS hDD hk hGap
    (walkStep hIS hS k r u v b h t₀ hk hHC hIL hHalf hLow hSG (ht t₀ le_rfl))
end ReciprocityTheory.ChartRestriction.DS.Lap
