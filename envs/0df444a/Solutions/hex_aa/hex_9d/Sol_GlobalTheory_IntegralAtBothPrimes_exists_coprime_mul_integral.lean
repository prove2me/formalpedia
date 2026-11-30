-- Prove2me | solution 1 for GlobalTheory.IntegralAtBothPrimes.exists_coprime_mul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:33.481348+00:00
-- url     : https://prove2.me/submissions/435a20d8-baec-435c-a214-ea69138de3c0

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_IntegralAtBothPrimes_den_coprime_of_norm_le_one
import Theorems.hex_74.hex_3f.Thm_GlobalTheory_IntegralAtBothPrimes_isIntegral_of_quadratic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_7a.hex_2b.Thm_GlobalTheory_PlaceComponents_atPbar_eq
import Theorems.hex_39.hex_f1.Thm_GlobalTheory_PlaceComponents_exists_trace_norm
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_PlaceComponents_homP_conjK
import Theorems.hex_03.hex_6a.Thm_P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.IntegralAtBothPrimes
namespace GlobalTheory.IntegralAtBothPrimes
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (c : D.host.K)
    (h1 : ‖atP D lam c‖ ≤ 1) (h2 : ‖atPbar D lam c‖ ≤ 1) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ z : 𝓞 D.host.K, (s : D.host.K) * c = (z : D.host.K) := by
  rw [atP₂] at h1
  rw [atPbar_eq, ← homP_conjK] at h2
  obtain ⟨t, n, ht, hn⟩ := exists_trace_norm D c
  have ht1 : ‖(t : ℂ_[p])‖ ≤ 1 := by
    have := congrArg (homP D lam) ht
    rw [map_add, map_ratCast] at this
    rw [← this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hn1 : ‖(n : ℂ_[p])‖ ≤ 1 := by
    have := congrArg (homP D lam) hn
    rw [map_mul, map_ratCast] at this
    rw [← this, norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  refine ⟨t.den * n.den, Nat.Coprime.mul_left (den_coprime_of_norm_le_one t ht1) (den_coprime_of_norm_le_one n hn1), ?_⟩
  have et : (t : D.host.K) * (t.den : D.host.K) = (t.num : D.host.K) := by
    exact_mod_cast congrArg (fun x : ℚ => (x : D.host.K)) (Rat.mul_den_eq_num t)
  have en : (n : D.host.K) * (n.den : D.host.K) = (n.num : D.host.K) := by
    exact_mod_cast congrArg (fun x : ℚ => (x : D.host.K)) (Rat.mul_den_eq_num n)
  have hi : IsIntegral ℤ (((t.den * n.den : ℕ) : D.host.K) * c) := by
    refine isIntegral_of_quadratic _ (t.num * n.den) (t.den ^ 2 * n.den * n.num) ?_
    push_cast
    rw [← et, ← en, ← ht, ← hn]
    ring
  exact ⟨⟨_, hi⟩, rfl⟩
end GlobalTheory.IntegralAtBothPrimes
