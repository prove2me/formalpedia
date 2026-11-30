-- Prove2me | solution 1 for GlobalTheory.MomDisc.norm_disc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:43:29.480135+00:00
-- url     : https://prove2.me/submissions/816910b3-51f9-4c5d-b385-8b4cd8917fcb

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_4f.hex_0b.Thm_GlobalTheory_MomDisc_cubic_root
import Theorems.hex_19.hex_57.Thm_GlobalTheory_MomDisc_disc_of_roots
import Theorems.hex_96.hex_79.Thm_GlobalTheory_MomDisc_exists_reps
import Theorems.hex_09.hex_23.Thm_GlobalTheory_MomDisc_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk


section
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
namespace GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]
private lemma notMem_lattice_of_two_mul_mem_of_odd_index {L L' : PeriodPair} {N : ℕ} (hodd : Odd N)
    (hN : ∀ x ∈ L'.lattice, (N : ℂ) * x ∈ L.lattice) {u : ℂ} (h2 : 2 * u ∈ L.lattice)
    (hu : u ∉ L.lattice) : u ∉ L'.lattice := by
  intro h
  obtain ⟨k, rfl⟩ := hodd
  apply hu
  have h3 : (k : ℂ) * (2 * u) ∈ L.lattice := by
    have h4 := nsmul_mem h2 k
    rwa [nsmul_eq_mul] at h4
  have h5 := sub_mem (hN u h) h3
  convert h5 using 1; push_cast; ring
end GlobalTheory.MomDisc
end

set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomDisc
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (L' : PeriodPair) (N : ℕ), q ≠ 2 → M.Ok → Nat.Coprime N (2 * q) →
    M.L.lattice ≤ L'.lattice → (∀ x ∈ L'.lattice, (N : ℂ) * x ∈ M.L.lattice) →
    ‖M.ι (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2)‖ = ‖M.ι (M.L.g₂ ^ 3 - 27 * M.L.g₃ ^ 2)‖ := by
  intro q hq M L' N hq2 hOk hN hLL hNL
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hN
    omega
  have hodd : Odd N := by
    have h2 : Nat.Coprime N 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 q) hN
    rcases Nat.even_or_odd N with he | ho
    · exfalso
      have h3 : 2 ∣ Nat.gcd N 2 := Nat.dvd_gcd (even_iff_two_dvd.mp he) dvd_rfl
      rw [Nat.Coprime.gcd_eq_one h2] at h3
      omega
    · exact ho
  have hNq : Nat.Coprime N q := Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hN
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq.out).mpr (Ne.symm hq2)
  have hc : Nat.Coprime (2 * N) q := Nat.Coprime.mul_left h2q hNq
  have hc0 : M.c ≠ 0 := by
    have h := hOk
    unfold GlobalTheory.MomOne.Mdl.Ok at h
    exact h.1
  have hγ : ‖M.ι (M.c ^ 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero M.ι).mpr (pow_ne_zero 2 hc0))
  have nz : ∀ {x : ℂ}, ‖M.ι x‖ = ‖M.ι (M.c ^ 2)‖ → x ≠ 0 := by
    intro x hx h0
    apply hγ
    rw [← hx, h0, map_zero, norm_zero]
  obtain ⟨T, T1, T2, T3⟩ := exists_reps M.L L' N hN0 hLL hNL
  have hω₁ := M.L.ω₁_mem_lattice
  have hω₂ := M.L.ω₂_mem_lattice
  have a1 : 2 * (M.L.ω₁ / 2) ∈ M.L.lattice := by convert hω₁ using 1; ring
  have a2 : 2 * (M.L.ω₂ / 2) ∈ M.L.lattice := by convert hω₂ using 1; ring
  have a3 : 2 * ((M.L.ω₁ + M.L.ω₂) / 2) ∈ M.L.lattice := by
    convert add_mem hω₁ hω₂ using 1; ring
  have n1 : M.L.ω₁ / 2 ∉ M.L.lattice := M.L.ω₁_div_two_notMem_lattice
  have n2 : M.L.ω₂ / 2 ∉ M.L.lattice := M.L.ω₂_div_two_notMem_lattice
  have n3 : (M.L.ω₁ + M.L.ω₂) / 2 ∉ M.L.lattice := by
    intro h
    have h' := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := M.L) (α := 1 / 2)
      (β := 1 / 2)).not.mpr (by norm_num)
    apply h'
    convert h using 1; push_cast; ring
  have d21 : 2 * (M.L.ω₂ / 2 - M.L.ω₁ / 2) ∈ M.L.lattice := by
    convert sub_mem hω₂ hω₁ using 1; ring
  have e21 : M.L.ω₂ / 2 - M.L.ω₁ / 2 ∉ M.L.lattice := by
    intro h
    apply n3
    convert add_mem h hω₁ using 1; ring
  have d31 : 2 * ((M.L.ω₁ + M.L.ω₂) / 2 - M.L.ω₁ / 2) ∈ M.L.lattice := by
    convert hω₂ using 1; ring
  have e31 : (M.L.ω₁ + M.L.ω₂) / 2 - M.L.ω₁ / 2 ∉ M.L.lattice := by
    intro h
    apply n2
    convert h using 1; ring
  have d32 : 2 * ((M.L.ω₁ + M.L.ω₂) / 2 - M.L.ω₂ / 2) ∈ M.L.lattice := by
    convert hω₁ using 1; ring
  have e32 : (M.L.ω₁ + M.L.ω₂) / 2 - M.L.ω₂ / 2 ∉ M.L.lattice := by
    intro h
    apply n1
    convert h using 1; ring
  have m1 := notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL a1 n1
  have m2 := notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL a2 n2
  have m3 := notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL a3 n3
  have k12 := key M L' N hOk hc hLL hNL T T1 T2 T3 a2 a1 m2 m1 (notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL d21 e21)
  have k13 := key M L' N hOk hc hLL hNL T T1 T2 T3 a3 a1 m3 m1 (notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL d31 e31)
  have k23 := key M L' N hOk hc hLL hNL T T1 T2 T3 a3 a2 m3 m2 (notMem_lattice_of_two_mul_mem_of_odd_index hodd hNL d32 e32)
  rw [disc_of_roots (cubic_root L' (hLL a1) m1) (cubic_root L' (hLL a2) m2)
      (cubic_root L' (hLL a3) m3) (nz k12.1) (nz k13.1) (nz k23.1),
    disc_of_roots (cubic_root M.L a1 n1) (cubic_root M.L a2 n2) (cubic_root M.L a3 n3)
      (nz k12.2) (nz k13.2) (nz k23.2)]
  simp only [map_mul, map_pow, norm_mul, norm_pow, k12.1, k13.1, k23.1, k12.2, k13.2, k23.2]
end GlobalTheory.MomDisc
