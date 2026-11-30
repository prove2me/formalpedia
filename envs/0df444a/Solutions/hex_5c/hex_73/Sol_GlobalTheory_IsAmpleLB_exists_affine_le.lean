-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_affine_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:09:30.644+00:00
-- url     : https://prove2.me/submissions/c0a10622-794d-470f-bcbb-b3f8db04298f

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_15.hex_2f.Thm_GlobalTheory_IsAmpleLB_quasiSeparatedSpace
import Theorems.hex_b7.hex_fc.Thm_GlobalTheory_exists_nonzeroLocus_eq_basicOpen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (h : IsAmpleLB L) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, x ∈ nonzeroLocus s ∧ nonzeroLocus s ≤ U ∧ IsAffineOpen (nonzeroLocus s) := by
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  obtain ⟨n, hn, s, hs, ha⟩ := h.exists_affine x
  obtain ⟨f, hf, hxf⟩ := ha.exists_basicOpen_le (V := U) ⟨x, hx⟩ hs
  obtain ⟨k, hk, u, hu⟩ := exists_nonzeroLocus_eq_basicOpen h.isLB s f
  exact ⟨n * k, Nat.mul_pos hn hk, u, hu.ge hxf, hu.le.trans hf, hu ▸ ha.basicOpen f⟩
end IsAmpleLB
end GlobalTheory
