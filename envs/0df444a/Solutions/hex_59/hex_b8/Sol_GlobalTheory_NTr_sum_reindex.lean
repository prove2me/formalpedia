-- Prove2me | solution 1 for GlobalTheory.NTr.sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:56.203717+00:00
-- url     : https://prove2.me/submissions/1ee59ae3-a41b-4312-b0f5-db9473153776

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.NTr
open Classical
namespace GlobalTheory.NTr
theorem _root_.solution (p : ℕ) [hpf : Fact p.Prime] (L m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ L) {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∑ a ∈ Finset.univ.filter (fun a : (ZMod (p ^ L))ˣ => (a : ZMod (p ^ L)).val ≡ 1 [MOD p ^ m]), g (a : ZMod (p ^ L)).val
      = ∑ k ∈ Finset.range (p ^ (L - m)), g (1 + p ^ m * k) := by
  have hp : p.Prime := hpf.out
  have hp1 : 1 < p := hp.one_lt
  have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) hp1
  have hN : p ^ m * p ^ (L - m) = p ^ L := by rw [← pow_add, Nat.add_sub_cancel' hm]
  have cop : ∀ k : ℕ, Nat.Coprime (1 + p ^ m * k) (p ^ L) := by
    intro k
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have h2 : p ∣ p ^ m * k := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k
    exact hp.not_dvd_one ((Nat.dvd_add_left h2).mp h)
  have hlt : ∀ k < p ^ (L - m), 1 + p ^ m * k < p ^ L := by
    intro k hk
    have : p ^ m * (k + 1) ≤ p ^ m * p ^ (L - m) := Nat.mul_le_mul_left _ hk
    rw [hN] at this
    nlinarith
  have hval : ∀ k < p ^ (L - m), ((ZMod.unitOfCoprime (1 + p ^ m * k) (cop k) : (ZMod (p ^ L))ˣ) : ZMod (p ^ L)).val = 1 + p ^ m * k := by
    intro k hk
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt k hk)]
  symm
  refine Finset.sum_bij (fun k _ => ZMod.unitOfCoprime (1 + p ^ m * k) (cop k)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hval k hk]
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  · intro k hk k' hk' h
    rw [Finset.mem_range] at hk hk'
    have := congrArg (fun u : (ZMod (p ^ L))ˣ => (u : ZMod (p ^ L)).val) h
    rw [hval k hk, hval k' hk'] at this
    have h3 : p ^ m * k = p ^ m * k' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hv : (b : ZMod (p ^ L)).val % p ^ m = 1 := by
      have := hb; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hpm]
    have hvl : (b : ZMod (p ^ L)).val < p ^ L := ZMod.val_lt _
    have hdm := Nat.div_add_mod ((b : ZMod (p ^ L)).val) (p ^ m)
    rw [hv] at hdm
    set k := (b : ZMod (p ^ L)).val / p ^ m
    have hk : k < p ^ (L - m) := by
      by_contra hc
      push_neg at hc
      have : p ^ m * p ^ (L - m) ≤ p ^ m * k := Nat.mul_le_mul_left _ hc
      rw [hN] at this
      omega
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    have : 1 + p ^ m * k = (b : ZMod (p ^ L)).val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · intro k hk
    rw [hval k (Finset.mem_range.mp hk)]
end GlobalTheory.NTr
