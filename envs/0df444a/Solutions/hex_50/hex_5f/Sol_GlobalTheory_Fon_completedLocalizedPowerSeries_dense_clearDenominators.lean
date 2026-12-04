-- Prove2me | solution 1 for GlobalTheory.Fon.completedLocalizedPowerSeries_dense_clearDenominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:35:38.950418+00:00
-- url     : https://prove2.me/submissions/35ce68b3-fcef-4df4-892e-64b8dd7b4034

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Theorems.hex_c8.hex_93.Thm_GlobalTheory_Fon_ofLoc_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ)
variable {l}
variable (l) (R : Type) [CommRing R]
variable {l R}
namespace GlobalTheory.Fon
theorem _root_.solution (x : completedLocalizedPowerSeriesRing l R) (k : ℕ) :
    ∃ (a : R⟦X⟧) (m : ℕ), (l : completedLocalizedPowerSeriesRing l R) ^ k ∣ x * ιE l R (X ^ m) - ιE l R a := by
  obtain ⟨y, hy⟩ := exists_loc x k
  obtain ⟨⟨a, _, m, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (X : R⟦X⟧)) y
  refine ⟨a, m, ?_⟩
  rw [← ofLoc_alg, ← ofLoc_alg, ← h, map_mul, ← sub_mul]
  exact hy.mul_right _
end GlobalTheory.Fon
