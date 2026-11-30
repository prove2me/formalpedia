-- Prove2me | solution 1 for GlobalTheory.LTLog.coeff_pow_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:27:08.686188+00:00
-- url     : https://prove2.me/submissions/14206abd-baec-4106-a900-982fdf39b198

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) {m k : ℕ}
    (h : k < m) : PowerSeries.coeff k (u ^ m) = 0 := by
  obtain ⟨v, rfl⟩ := PowerSeries.X_dvd_iff.2 hu
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
end GlobalTheory.LTLog
