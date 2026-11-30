-- Prove2me | solution 1 for GlobalTheory.LTLog.dvd_coeff_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:26:56.164565+00:00
-- url     : https://prove2.me/submissions/fe5bfd5e-0168-4f99-8751-5b6ef6b3ddfa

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
include hf
omit [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution (m k : ℕ) (hk : k ≠ Nat.card (IsLocalRing.ResidueField A) * m) :
    π ∣ PowerSeries.coeff k (f ^ m) := by
  have h1 : PowerSeries.C π ∣ f - PowerSeries.X ^ Nat.card (IsLocalRing.ResidueField A) := by
    choose c hc using hf.dvd_coeff_sub
    refine ⟨PowerSeries.mk c, ?_⟩
    ext n
    rw [hc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  obtain ⟨u, hu⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ m)
  have := congrArg (PowerSeries.coeff k) hu
  rw [map_sub, ← pow_mul, PowerSeries.coeff_X_pow, if_neg hk, sub_zero,
    PowerSeries.coeff_C_mul] at this
  exact ⟨_, this⟩
end GlobalTheory.LTLog
