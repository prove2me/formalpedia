-- Prove2me | solution 1 for OAI.ShortDraftHeckeBridge.baseChangeChar_prime_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:15:39.880329+00:00
-- url     : https://prove2.me/submissions/e5ca45dd-6f0f-4374-8589-bb090f343eac

import Definitions.hex_6e.hex_99.Def_OAI_NumberTheory_DirichletL_Hecke_NormFiberCharacters
import Definitions.hex_c0.hex_98.Def_OAI_NumberTheory_DirichletL_Hecke_LocalEulerIdentities
import Theorems.hex_0f.hex_4a.Thm_OAI_ShortDraftHeckeBridge_char_prime_zero_of_dvd_level
import Theorems.hex_e7.hex_54.Thm_OAI_ShortDraftHeckeBridge_baseChangeChar_prime_zero_of_dvd_q
import Theorems.hex_ad.hex_6d.Thm_OAI_ShortDraftHeckeBridge_baseChangeChar_apply_of_coprime
import Theorems.hex_cb.hex_6c.Thm_OAI_ShortDraftHeckeBridge_baseChangeChar_three
import Theorems.hex_f8.hex_03.Thm_OAI_ShortDraftHeckeBridge_chiMinusThree_three


set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open OAI.ShortDraftHeckeBridge
namespace OAI.ShortDraftHeckeBridge
theorem _root_.solution {q p : ℕ}
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    baseChangeChar χ p = χ p * chiMinusThree p := by
  by_cases hq : p ∣ q
  · rw [baseChangeChar_prime_zero_of_dvd_q χ hp hq,
      char_prime_zero_of_dvd_level χ hp hq, zero_mul]
  by_cases h3 : p = 3
  · subst p
    rw [baseChangeChar_three, chiMinusThree_three, mul_zero]
  have hn3 : ¬p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hd with h1 | h3'
    · exact hp.ne_one h1
    · exact h3 h3'
  have hnot : ¬p ∣ q * 3 := by
    intro hd
    rcases hp.dvd_mul.mp hd with hq' | h3'
    · exact hq hq'
    · exact hn3 h3'
  exact baseChangeChar_apply_of_coprime χ p
    (hp.coprime_iff_not_dvd.mpr hnot)
end OAI.ShortDraftHeckeBridge
