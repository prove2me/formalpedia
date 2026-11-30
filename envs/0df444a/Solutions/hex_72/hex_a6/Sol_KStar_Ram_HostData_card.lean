-- Prove2me | solution 1 for KStar.Ram.HostData.card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:08:42.326861+00:00
-- url     : https://prove2.me/submissions/661624f7-79f7-48d1-9a10-7f00c2866695

import Definitions.hex_d7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_TwoPower
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
import Definitions.hex_e8.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostDegree
import Theorems.hex_30.hex_76.Thm_KStar_Ram_HostData_disjoint
import Theorems.hex_95.hex_cf.Thm_KStar_Ram_card_evenPart
import Theorems.hex_0a.hex_f4.Thm_KStar_Ram_card_evenPart_condDvd_two_pow
import Theorems.hex_7f.hex_18.Thm_KStar_Ram_mem_condDvd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps χ : DirichletCharacter ℂ N}
private theorem hostDegree_card_sup {G : Type*} [CommGroup G] (H K : Subgroup G) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have h1 := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) K (H ⊔ K) bot_le le_sup_right
  have h2 := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (K ⊓ H) H bot_le inf_le_right
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h1 h2
  rw [Subgroup.relIndex_sup_right] at h1
  rw [Subgroup.inf_relIndex_right, inf_comm] at h2
  rw [← h1, ← h2]
  ring
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps χ : DirichletCharacter ℂ N}
namespace KStar.Ram
namespace HostData
theorem _root_.solution (h : HostData n d q₁ ch ps χ) :
    ∃ s o : ℕ, Nat.card ↥(evenPart (condDvd N (4 * n)) ⊓ Subgroup.zpowers χ) = 2 ^ s ∧
      s ≤ condExp 2 χ - 2 ∧ orderOf χ = 2 ^ s * o ∧
      Nat.card (hostChars n ch ps χ) = 4 * n * o ∧
      Nat.card (evenPart (hostChars n ch ps χ)) = 2 * n * o ∧
      8 ∣ Nat.card (evenPart (hostChars n ch ps χ)) := by
  obtain ⟨hA, hdisj⟩ := h.disjoint
  obtain ⟨⟨e, he, rfl⟩, hN, -, -, -, -, ⟨-, hodd, -⟩, -⟩ := h
  have h4 : 4 * 2 ^ e = 2 ^ (e + 2) := by ring
  have hB : Nat.card (evenPart (condDvd N (4 * 2 ^ e))) = 2 ^ e := by
    rw [h4] at hN ⊢
    rw [card_evenPart_condDvd_two_pow hN, Nat.add_sub_cancel]
  have haN : 2 ^ condExp 2 χ ∣ N := (Nat.ordProj_dvd _ 2).trans χ.conductor_dvd_level
  have hle : evenPart (condDvd N (4 * 2 ^ e)) ⊓ Subgroup.zpowers χ ≤
      evenPart (condDvd N (2 ^ condExp 2 χ)) := by
    rintro ψ ⟨h1, ⟨k, h2⟩⟩
    obtain ⟨h3, h5⟩ := ((card_evenPart _).1 ψ).1 h1
    refine ((card_evenPart _).1 ψ).2 ⟨(mem_condDvd_iff _ ψ).1.2 ?_, h5⟩
    have h6 := (mem_condDvd_iff _ ψ).1.1 h3
    rw [h4] at h6
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h6
    have h7 : ψ.conductor ∣ χ.conductor := by
      rw [← h2]
      exact conductor_zpow_dvd χ k
    rw [hj] at h7 ⊢
    exact pow_dvd_pow 2
      ((Nat.prime_two.pow_dvd_iff_le_factorization χ.conductor_ne_zero).1 h7)
  have hdv := Subgroup.card_dvd_of_le hle
  rw [card_evenPart_condDvd_two_pow haN] at hdv
  obtain ⟨s, hs, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdv
  have hdv2 := Subgroup.card_dvd_of_le
    (inf_le_right : evenPart (condDvd N (4 * 2 ^ e)) ⊓ Subgroup.zpowers χ ≤ _)
  rw [hcard, Nat.card_zpowers] at hdv2
  obtain ⟨o, ho⟩ := hdv2
  have hC : Nat.card ↥(evenPart (condDvd N (4 * 2 ^ e)) ⊔ Subgroup.zpowers χ) = 2 ^ e * o := by
    have h1 := hostDegree_card_sup (evenPart (condDvd N (4 * 2 ^ e))) (Subgroup.zpowers χ)
    rw [hcard, hB, Nat.card_zpowers, ho] at h1
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ s by positivity)
    rw [h1]
    ring
  have hH : Nat.card (hostChars (2 ^ e) ch ps χ) = 4 * 2 ^ e * o := by
    have h1 := hostDegree_card_sup (Subgroup.closure ({ch, ps} : Set (DirichletCharacter ℂ N)))
      (evenPart (condDvd N (4 * 2 ^ e)) ⊔ Subgroup.zpowers χ)
    rw [hdisj.eq_bot, Subgroup.card_bot, mul_one, hA, hC, ← mul_assoc] at h1
    exact h1
  have hmem : ch ∈ hostChars (2 ^ e) ch ps χ :=
    Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  have hE : Nat.card (evenPart (hostChars (2 ^ e) ch ps χ)) = 2 * 2 ^ e * o := by
    have h1 := (card_evenPart _).2 ⟨ch, hmem, hodd⟩
    rw [hH] at h1
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [← h1]
    ring
  refine ⟨s, o, hcard, hs, ho, hH, hE, ?_⟩
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [hE]
  exact ⟨2 ^ f * o, by ring⟩
end HostData
end KStar.Ram
