-- Prove2me | solution 1 for KStar.TotallyRealRoots.nu_of_neg_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:29.475718+00:00
-- url     : https://prove2.me/submissions/9effe77c-0b8f-49a7-b3fe-093acd046c11

import Definitions.hex_45.hex_1b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFormula
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
import Theorems.hex_51.hex_9e.Thm_KStar_TotallyRealRoots_le_nu_iff
import Theorems.hex_12.hex_f8.Thm_KStar_TotallyRealRoots_nu_pos_iff
import Theorems.hex_d9.hex_fa.Thm_KStar_TotallyRealRoots_nu_two_of_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem nf_nu_le {U : Subgroup ℤ_[l]ˣ} {u : ℤ_[l]ˣ} (hu : u ∈ U) (tr : ℕ) :
    nu l U tr ≤ emultiplicity (l : ℤ_[l]) ((u : ℤ_[l]) ^ tr - 1) := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [le_nu_iff] at hn
  exact le_emultiplicity_of_pow_dvd (hn u hu)
private theorem nf_not_dvd_two (hl : l ≠ 2) : ¬ (l : ℤ_[l]) ∣ 2 := by
  intro h
  have h2 : (l : ℤ_[l]) ∣ ((2 : ℕ) : ℤ_[l]) := by simpa using h
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff] at h2
  exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution {U : Subgroup ℤ_[l]ˣ} (h : -1 ∈ U) {tr : ℕ} (htr : Odd tr) :
    nu l U tr = (if l = 2 then 1 else 0) ∧ (l ≠ 2 → Even (resOrder l U)) := by
  have key : ∀ {t : ℕ}, Odd t → nu l U t ≤ emultiplicity (l : ℤ_[l]) 2 := by
    intro t ht
    have := nf_nu_le h t
    have e : (((-1 : ℤ_[l]ˣ)) : ℤ_[l]) ^ t - 1 = -2 := by
      rw [Units.val_neg, Units.val_one, ht.neg_one_pow]; ring
    rwa [e, emultiplicity_neg] at this
  have odd : l ≠ 2 → ∀ {t : ℕ}, Odd t → nu l U t = 0 := by
    intro hl t ht
    have := key ht
    rw [emultiplicity_eq_zero.2 (nf_not_dvd_two hl)] at this
    exact le_antisymm this bot_le
  refine ⟨?_, fun hl => ?_⟩
  · split_ifs with hl
    · subst hl
      refine le_antisymm ?_ (nu_two_of_odd U htr).2
      have hs : emultiplicity ((2 : ℕ) : ℤ_[2]) 2 = 1 := by
        simpa using emultiplicity_pow_self_of_prime (PadicInt.prime_p (p := 2)) 1
      exact hs ▸ key htr
    · exact odd hl htr
  · by_contra hn
    have h0 := odd hl (Nat.not_even_iff_odd.mp hn)
    have := (nu_pos_iff U (resOrder l U)).mpr dvd_rfl
    exact this.ne' h0
end KStar.TotallyRealRoots
