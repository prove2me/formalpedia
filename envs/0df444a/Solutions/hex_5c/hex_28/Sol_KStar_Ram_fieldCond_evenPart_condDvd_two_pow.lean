-- Prove2me | solution 1 for KStar.Ram.fieldCond_evenPart_condDvd_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:51:15.186144+00:00
-- url     : https://prove2.me/submissions/720af414-ebe9-465c-834e-22e06eee2d4e

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_d7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_TwoPower
import Theorems.hex_0a.hex_f4.Thm_KStar_Ram_card_evenPart_condDvd_two_pow
import Theorems.hex_75.hex_54.Thm_KStar_Ram_annihilator_charKer
import Theorems.hex_64.hex_44.Thm_KStar_Ram_fieldCond_sup
import Theorems.hex_7f.hex_1d.Thm_KStar_Ram_localPart_eq_one_iff
import Theorems.hex_7f.hex_18.Thm_KStar_Ram_mem_condDvd_iff
import Theorems.hex_5f.hex_cb.Thm_KStar_Ram_ramIdx_eq_ramIdxUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
theorem _root_.solution {k : ℕ} (hk : 2 ^ k ∣ N) (h3 : 3 ≤ k) :
    fieldCond (evenPart (condDvd N (2 ^ k))) = 2 ^ k ∧
      ramIdx 2 (evenPart (condDvd N (2 ^ k))) = 2 ^ (k - 2) ∧
      resDeg 2 (evenPart (condDvd N (2 ^ k))) = 1 := by
  have hcard := card_evenPart_condDvd_two_pow hk
  set X := evenPart (condDvd N (2 ^ k)) with hX
  have hXle : X ≤ condDvd N (2 ^ k) := inf_le_left
  have hF := (fieldCond_sup X X 1).2.2
  have hram : ramIdx 2 X = Nat.card X := by
    have hbot : (localPart N 2).ker ⊓ X = ⊥ := by
      rw [eq_bot_iff]
      rintro ψ ⟨h1, h2⟩
      have h1' : ¬ 2 ∣ ψ.conductor := (localPart_eq_one_iff 2 ψ).2.1 h1
      have h2' : ψ.conductor ∣ 2 ^ k := (mem_condDvd_iff _ _).1.1 (hXle h2)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2'
      rw [Subgroup.mem_bot, eq_one_iff_conductor_eq_one, hj]
      rcases j with _ | j
      · rfl
      · exact absurd (hj ▸ dvd_pow_self 2 (Nat.succ_ne_zero j)) h1'
    unfold ramIdx
    rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right, hbot, Subgroup.relIndex_bot_left]
  refine ⟨?_, hram.trans hcard, ?_⟩
  · obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ((hF _).2 hXle)
    rw [hj]
    rcases hjk.eq_or_lt with rfl | hlt
    · rfl
    · exfalso
      have hle : X ≤ condDvd N (2 ^ (k - 1)) :=
        (hF _).1 (hj ▸ pow_dvd_pow 2 (by omega))
      have hle' : X ≤ evenPart (condDvd N (2 ^ (k - 1))) := le_inf hle inf_le_right
      have h := Subgroup.card_le_of_le hle'
      rw [hcard, card_evenPart_condDvd_two_pow ((pow_dvd_pow 2 (Nat.sub_le k 1)).trans hk)] at h
      have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h
      omega
  · have e2 : ramIdxUnits 2 (charKer X) * (inertiaUnits N 2 ⊔ charKer X).index =
        (charKer X).index := by
      unfold ramIdxUnits
      rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', ← Subgroup.relIndex_sup_right,
        Subgroup.relIndex_mul_index le_sup_right]
    rw [← ramIdx_eq_ramIdxUnits, hram, ← (annihilator_charKer X ⊥).2.2] at e2
    have hpos : 0 < Nat.card X := Nat.card_pos
    have h1 : (inertiaUnits N 2 ⊔ charKer X).index = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [e2, mul_one])
    unfold resDeg
    rw [Subgroup.index_eq_one.1 h1, Subgroup.relIndex_top_left]
end KStar.Ram
