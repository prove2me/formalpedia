-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:38.307301+00:00
-- url     : https://prove2.me/submissions/6ece7e4a-f3a5-413c-92e9-11291f1f91e8

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_49.hex_f6.Thm_GlobalTheory_exists_finset_iSup_eq_top
import Theorems.hex_2b.hex_dc.Thm_GlobalTheory_exists_common_pow
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (h : IsAmpleLB L) :
    ∃ n, 1 ≤ n ∧ ∃ (N : ℕ) (s : Fin (N + 1) → (lbPow L n).Sec),
      (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i)) := by
  have := h.compactSpace
  choose n hn s hx ha using h.exists_affine
  obtain ⟨T, hT⟩ := exists_finset_iSup_eq_top (fun x => nonzeroLocus (s x)) hx
  obtain ⟨N, hN, t, ht⟩ := exists_common_pow (fun x : T => n x) (fun x => hn x) (fun x => s x)
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨N, hN, c, Fin.cons DVR.SecOps.secZero fun i => t (e.symm i), top_le_iff.1 (hT.ge.trans (iSup_le fun x =>
    le_iSup_of_le (e x).succ ?_)), fun i => ?_⟩
  · rw [Fin.cons_succ, e.symm_apply_apply, ht]
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, nonzeroLocus_secZero]
      exact isAffineOpen_bot X
    · rw [Fin.cons_succ, ht]
      exact ha _
end IsAmpleLB
end GlobalTheory
