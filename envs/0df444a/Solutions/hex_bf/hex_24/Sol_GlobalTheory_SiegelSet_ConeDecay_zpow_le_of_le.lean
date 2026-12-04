-- Prove2me | solution 1 for GlobalTheory.SiegelSet.ConeDecay.zpow_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:26:19.678322+00:00
-- url     : https://prove2.me/submissions/2a433df1-a345-4467-ad37-01aec5dab8f2

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.ConeDecay
namespace GlobalTheory.SiegelSet.ConeDecay
theorem _root_.solution {m t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (ht : m ≤ t) {K : ℕ} {e : ℤ} (h1 : -(K : ℤ) ≤ e)
    (h2 : e ≤ K) : t ^ e ≤ m⁻¹ ^ K * (1 + t) ^ K := by
  have ht0 : 0 < t := hm.trans_le ht
  have hmi : 1 ≤ m⁻¹ := (one_le_inv₀ hm).2 hm1
  have hA : 1 ≤ m⁻¹ ^ K := one_le_pow₀ hmi
  have hB : 1 ≤ (1 + t) ^ K := one_le_pow₀ (by linarith)
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have hk : k ≤ K := by omega
    rw [zpow_natCast]
    calc t ^ k ≤ (1 + t) ^ k := pow_le_pow_left₀ ht0.le (by linarith) k
      _ ≤ (1 + t) ^ K := pow_le_pow_right₀ (by linarith) hk
      _ ≤ m⁻¹ ^ K * (1 + t) ^ K := le_mul_of_one_le_left (by positivity) hA
  · have hk : k ≤ K := by omega
    rw [zpow_neg, zpow_natCast]
    calc (t ^ k)⁻¹ ≤ (m ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le ht k)
      _ = m⁻¹ ^ k := (inv_pow m k).symm
      _ ≤ m⁻¹ ^ K := pow_le_pow_right₀ hmi hk
      _ ≤ m⁻¹ ^ K * (1 + t) ^ K := le_mul_of_one_le_right (by positivity) hB
end GlobalTheory.SiegelSet.ConeDecay
