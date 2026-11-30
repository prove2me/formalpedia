-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.pull_of_isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:21:09.299415+00:00
-- url     : https://prove2.me/submissions/f72c22ca-6c2f-4c16-b719-2ec44f01686d

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (f : Y ⟶ X) [IsAffineHom f] : IsAmpleLB (L.pull f) := by
  have := h.compactSpace
  refine ⟨LB.isLB_pull h.isLB f, QuasiCompact.compactSpace_of_compactSpace f, fun y => ?_⟩
  obtain ⟨n, hn, s, hs, ha⟩ := h.exists_affine (f y)
  have e := nonzeroLocus_secPowPull s f
  exact ⟨n, hn, secPowPull s f, e.ge hs, e ▸ ha.preimage f⟩
end IsAmpleLB
end GlobalTheory
