-- Prove2me | solution 1 for FactorialHypergraph.exists_progression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:33.929914+00:00
-- url     : https://prove2.me/submissions/255f3320-519a-4718-bdc2-27e272a8ce98

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Theorems.hex_07.hex_29.Thm_FactorialHypergraph_not_prime_of_proper_divisor
import Theorems.hex_f7.hex_21.Thm_FactorialHypergraph_coprime_modulus_primorial
import Theorems.hex_42.hex_70.Thm_FactorialHypergraph_exists_base
import Theorems.hex_2c.hex_3e.Thm_FactorialHypergraph_CoveringSystem_modulus_pos
import Theorems.hex_50.hex_e7.Thm_FactorialHypergraph_RainbowCover_exists_crt_class
import Theorems.hex_63.hex_36.Thm_FactorialHypergraph_RainbowCover_modulus_eq_prod
import Theorems.hex_af.hex_1b.Thm_FactorialHypergraph_RainbowCover_modulus_pos
import Theorems.hex_f8.hex_c5.Thm_FactorialHypergraph_mem_V
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber
import Theorems.hex_12.hex_60.Thm_FactorialHypergraph_mem_goodSet


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (hL : 3 ≤ L) (C : RainbowCover L) :
    ∃ base : ℕ, 2 * L.factorial < base ∧
      base ≤ 2 * L.factorial + 2 * (C.modulus * primorial L) ∧
      ∀ j : ℕ, base + j * (C.modulus * primorial L) ≤ (L + 1).factorial →
        base + j * (C.modulus * primorial L) ∈ goodSet L := by
  classical
  obtain ⟨A, hA, -⟩ := C.exists_crt_class
  set W : ℕ := primorial L with hWdef
  set M : ℕ := C.modulus with hMdef
  have hWpos : 0 < W := primorial_pos L
  have hMpos : 0 < M := C.modulus_pos
  have hcop : Nat.Coprime M W := coprime_modulus_primorial C
  obtain ⟨n₀, hn₀M, hn₀W⟩ := Nat.chineseRemainder hcop A 1
  set P : ℕ := M * W with hPdef
  have hPpos : 0 < P := Nat.mul_pos hMpos hWpos
  obtain ⟨base, hbase1, hbase2, hbase3⟩ := exists_base (c := 2 * L.factorial) hPpos n₀
  refine ⟨base, hbase1, hbase2, ?_⟩
  intro j hjX
  set n : ℕ := base + j * P with hn
  -- basic size facts
  have hfac_pos : 0 < L.factorial := L.factorial_pos
  have hlow : 2 * L.factorial < n := by
    simp only [hn]; omega
  -- `n ≡ n₀ (mod P)`
  have hnP : n ≡ n₀ [MOD P] := by
    show n % P = n₀ % P
    simp only [hn, Nat.add_mul_mod_self_right]
    exact hbase3
  have hnM : n ≡ A [MOD M] :=
    (Nat.ModEq.of_dvd ⟨W, rfl⟩ hnP).trans hn₀M
  have hnW : n ≡ 1 [MOD W] :=
    (Nat.ModEq.of_dvd ⟨M, by rw [hPdef]; ring⟩ hnP).trans hn₀W
  -- membership in the good set
  rw [mem_goodSet]
  refine ⟨⟨hlow, hjX⟩, ?_, ?_⟩
  · -- `L`-roughness
    intro p hp hpn
    by_contra hpL
    push_neg at hpL
    have hpW : p ∣ W := by
      rw [hWdef, primorial]
      exact Finset.dvd_prod_of_mem _ (by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp⟩)
    have h1 : n ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpW hnW
    have h2 : p ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp h1.symm
    have h3 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h2
    have h4 : n - (n - 1) = 1 := by omega
    rw [h4] at h3
    have := Nat.le_of_dvd one_pos h3
    have := hp.two_le
    omega
  · intro k hk1 hkL
    rcases Nat.lt_or_ge k 2 with hk | hk
    · -- `k = 1`: parity
      have hk1' : k = 1 := by omega
      subst hk1'
      have h2W : (2 : ℕ) ∣ W := by
        rw [hWdef, primorial]
        exact Finset.dvd_prod_of_mem _ (by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, Nat.prime_two⟩)
      have h1 : n ≡ 1 [MOD 2] := Nat.ModEq.of_dvd h2W hnW
      have h2 : (2 : ℕ) ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp h1.symm
      have hbig : 12 ≤ n := by
        have : 6 ≤ L.factorial := by
          calc 6 = Nat.factorial 3 := by norm_num
          _ ≤ L.factorial := Nat.factorial_le hL
        omega
      simp only [Nat.factorial_one]
      exact ⟨not_prime_of_proper_divisor h2 (by omega) (by omega), by omega⟩
    · -- `2 ≤ k ≤ L`: use the cover
      obtain ⟨q, hqQ, hqk⟩ := C.covers k (mem_V.mpr ⟨hk, hkL⟩)
      rw [mem_fiber] at hqk
      have hqM : q ∣ M := by
        rw [hMdef, RainbowCover.modulus_eq_prod]
        exact Finset.dvd_prod_of_mem _ hqQ
      have hnq : n ≡ k.factorial [MOD q] :=
        ((Nat.ModEq.of_dvd hqM hnM).trans (hA q hqQ)).trans hqk.2.symm
      have hkfac : k.factorial ≤ L.factorial := Nat.factorial_le hkL
      have hqdvd : q ∣ n - k.factorial :=
        (Nat.modEq_iff_dvd' (by omega)).mp hnq.symm
      have hqlt : q < L.factorial := C.mem_lt_factorial q hqQ
      have hq2 : 2 ≤ q := (C.prime_mem q hqQ).two_le
      exact ⟨not_prime_of_proper_divisor hqdvd (by omega) (by omega), by omega⟩
end FactorialHypergraph
