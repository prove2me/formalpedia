-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_hasNonzeroSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:41:16.490046+00:00
-- url     : https://prove2.me/submissions/3671ba94-3e80-4da9-8470-9d684c714057

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Theorems.hex_37.hex_c6.Thm_GlobalTheory_IsAmpleLB_eventually_exists_mem_nonzeroLocus_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {X : Scheme.{0}} {H L M N A B : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution [IsLocallyNoetherian X] [Nonempty X] (hA : IsAmpleLB A)
    (hM : M.IsLB) : ∃ q : ℕ, 1 ≤ q ∧ ∀ (P : LB X) (hP : P.IsLB),
      cls P hP = cls M hM + q • cls A hA.isLB → HasNonzeroSec P := by
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop 1).and (hA.eventually_exists_mem_nonzeroLocus_le hM
    (x := Classical.arbitrary X) (U := ⊤) trivial)).exists
  lift n to ℕ using zero_le_one.trans hn
  refine ⟨n, by exact_mod_cast hn, fun P hP e => ?_⟩
  obtain ⟨t, ht, -⟩ := h P hP (by rw [e, natCast_zsmul])
  exact ⟨t, sec_ne_zero_of_mem ht⟩
end IsAmpleLB
end GlobalTheory
