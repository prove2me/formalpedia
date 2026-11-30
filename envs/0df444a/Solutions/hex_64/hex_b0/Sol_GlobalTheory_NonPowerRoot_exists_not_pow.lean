-- Prove2me | solution 1 for GlobalTheory.NonPowerRoot.exists_not_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:14:03.34424+00:00
-- url     : https://prove2.me/submissions/bb7d91cb-8161-4405-9bc4-5a84cef860fe

import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Theorems.hex_db.hex_38.Thm_GlobalTheory_NonPowerRoot_norm_pow_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.NonPowerRoot
namespace GlobalTheory.NonPowerRoot
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K] (u : PadicAlgCl l) (hu : u ∈ K) (h1 : 1 < ‖u‖) :
    ∃ m : ℕ, 0 < m ∧ ∀ y ∈ K, ‖y‖ ^ (m + 1) ≠ ‖u‖ := by
  have hd : 0 < Module.finrank ℚ_[l] K := Module.finrank_pos
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have key : ∀ y ∈ K, 0 < ‖y‖ → ∃ k : ℤ, ‖y‖ ^ Module.finrank ℚ_[l] K = (l : ℝ) ^ k := by
    intro y hy hy0
    have h := norm_pow_finrank K ⟨y, hy⟩
    have h0 : Algebra.norm ℚ_[l] (⟨y, hy⟩ : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact (pow_pos hy0 _).ne' h
    exact ⟨_, h.trans (Padic.norm_eq_zpow_neg_valuation h0)⟩
  obtain ⟨k, hk⟩ := key u hu (by linarith)
  have hk0 : 0 < k := by
    have : (1 : ℝ) < (l : ℝ) ^ k := by
      rw [← hk]; exact one_lt_pow₀ h1 hd.ne'
    exact (one_lt_zpow_iff_right₀ hl).mp this
  refine ⟨k.toNat, by omega, fun y hy hyu => ?_⟩
  have hy0 : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h, zero_pow (Nat.succ_ne_zero _)] at hyu; linarith
    · exact h
  obtain ⟨a, ha⟩ := key y hy hy0
  have : (l : ℝ) ^ (a * ((k.toNat + 1 : ℕ) : ℤ)) = (l : ℝ) ^ k := by
    rw [zpow_mul, ← ha, ← hk, ← hyu, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
  have h3 : a * ((k.toNat + 1 : ℕ) : ℤ) = k := zpow_right_injective₀ (by linarith) hl.ne' this
  have h4 : ((k.toNat + 1 : ℕ) : ℤ) = k + 1 := by omega
  rw [h4] at h3
  rcases le_or_gt a 0 with h | h
  · nlinarith
  · nlinarith
end GlobalTheory.NonPowerRoot
