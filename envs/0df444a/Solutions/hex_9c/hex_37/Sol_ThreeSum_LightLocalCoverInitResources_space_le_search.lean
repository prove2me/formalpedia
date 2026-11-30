-- Prove2me | solution 1 for ThreeSum.LightLocalCoverInitResources.space_le_search
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:41:51.280824+00:00
-- url     : https://prove2.me/submissions/c79c026c-bd54-4289-b699-99471b52e671

import Definitions.hex_19.hex_8f.Def_Submission_ThreeSum_LightLocalCoverInit
import Definitions.hex_5d.hex_6f.Def_Submission_ThreeSum_LightLocalCoverResources
import Definitions.hex_e0.hex_6e.Def_Submission_ThreeSum_LightLocalCoverInitResources
import Theorems.hex_8e.hex_ca.Thm_ThreeSum_LightLocalCoverInitResources_space_bound
import Theorems.hex_e2.hex_19.Thm_ThreeSum_LightLocalCoverInitResources_envelope_le_search
import Theorems.hex_d5.hex_ea.Thm_ThreeSum_LightLocalCoverResources_envelope_le_search
import Theorems.hex_c1.hex_3d.Thm_ThreeSum_LightLocalCoverResources_space_bound
import Theorems.hex_ad.hex_6e.Thm_ThreeSum_LocalParameterBounds_envelope_le_search
import Definitions.hex_cb.hex_92.Def_WeightedCache3SUM_Alias_f0a4e431f2aa2c77


set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverInitResources
open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout
set_option maxHeartbeats 1500000
namespace ThreeSum.LightLocalCoverInitResources
theorem _root_.solution {n free : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    LightLocalCoverInit.space free (Scales.microHalf (Scales.inputBits n)) ≤
      free+Scales.localSearch 5000000 n :=
  (space_bound _ _).trans (Nat.add_le_add_left (envelope_le_search hh) free)
end ThreeSum.LightLocalCoverInitResources
