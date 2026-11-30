-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.exc_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:29.079916+00:00
-- url     : https://prove2.me/submissions/2666bb07-a77e-42bc-95c2-5042d9c85cc1

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {g d a l s : ℕ} (hg : 2 ≤ g) (ha : 0 < a) (had : a < d) (hl : l.Prime)
    (h : g ^ d - 1 ∣ (g ^ a - 1) * l ^ s) : Exc g d l := by
  refine ⟨hl, ?_⟩
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Nat.gcd d a := ⟨_, rfl⟩
  have h2 : g ^ d - 1 ∣ (g ^ e - 1) * l ^ s := by
    rw [he, ← Nat.pow_sub_one_gcd_pow_sub_one, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Dvd.intro _ rfl) h
  have hed : e ∣ d := he ▸ Nat.gcd_dvd_left d a
  have hea : e ≤ a := he ▸ Nat.gcd_le_right d ha
  have he0 : 0 < e := he ▸ Nat.gcd_pos_of_pos_right d ha
  have h2e : 2 * e ≤ d := by
    obtain ⟨c, rfl⟩ := hed
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  obtain ⟨M, hM⟩ : g ^ e - 1 ∣ g ^ d - 1 := Nat.pow_sub_one_dvd_pow_sub_one g hed
  have hD : 1 < g ^ e := Nat.one_lt_pow he0.ne' (by omega)
  have hd1 : 1 < g ^ d := Nat.one_lt_pow (by omega) (by omega)
  rw [hM] at h2
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow hl).1 (Nat.dvd_of_mul_dvd_mul_left (by omega) h2)
  have ht : t ≤ padicValNat l (g ^ d - 1) :=
    (padicValNat_dvd_iff_le (by omega)).1 ⟨_, by rw [hM, mul_comm]⟩
  have h3 : g ^ (d - e) ≤ l ^ t := by
    have h4 : g ^ d = g ^ e * g ^ (d - e) := by rw [← pow_add]; congr 1; omega
    have h5 : 1 ≤ l ^ t := Nat.one_le_pow _ _ hl.pos
    have h6 : g ^ d ≤ g ^ e * l ^ t := by
      obtain ⟨A, hA⟩ : ∃ A, g ^ e = A + 1 := ⟨g ^ e - 1, by omega⟩
      rw [hA] at hM ⊢
      rw [Nat.add_sub_cancel] at hM
      rw [add_mul]
      omega
    rw [h4] at h6
    exact Nat.le_of_mul_le_mul_left h6 (by omega)
  calc g ^ d < g ^ ((d - e) * 4) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = (g ^ (d - e)) ^ 4 := pow_mul _ _ _
    _ ≤ (l ^ t) ^ 4 := Nat.pow_le_pow_left h3 _
    _ = l ^ (4 * t) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hl.pos (by omega)
end GlobalTheory.MemN.GoodEx
