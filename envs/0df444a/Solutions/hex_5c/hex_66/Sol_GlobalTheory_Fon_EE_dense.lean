-- Prove2me | solution 1 for GlobalTheory.Fon.EE_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:44:19.232861+00:00
-- url     : https://prove2.me/submissions/1d950379-2f2a-409c-a7da-778fb0aa197e

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Theorems.hex_50.hex_5f.Thm_GlobalTheory_Fon_completedLocalizedPowerSeries_dense_clearDenominators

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
variable (l : ℕ) (O : Type) [CommRing O] (n : ℕ)
namespace GlobalTheory.Fon
theorem _root_.solution [NeZero n] (x : EE l O n) (k : ℕ) : ∃ (a : LetA O n) (m : ℕ),
    x * algebraMap (LetA O n) (EE l O n) (letπ ^ m) - algebraMap (LetA O n) (EE l O n) a ∈
      Ideal.span {(l : EE l O n) ^ k} := by
  choose a m h using fun i => completedLocalizedPowerSeries_dense_clearDenominators (x i) k
  refine ⟨fun i => a i * X ^ (Finset.univ.sup m - m i), Finset.univ.sup m,
    Ideal.mem_span_singleton.2 (pi_dvd.2 fun i => ?_)⟩
  have h1 : m i + (Finset.univ.sup m - m i) = Finset.univ.sup m :=
    Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ i))
  have h2 := (h i).mul_right (ιE l O (X ^ (Finset.univ.sup m - m i)))
  rw [sub_mul, mul_assoc, ← map_mul, ← map_mul, ← pow_add, h1] at h2
  exact h2
end GlobalTheory.Fon
