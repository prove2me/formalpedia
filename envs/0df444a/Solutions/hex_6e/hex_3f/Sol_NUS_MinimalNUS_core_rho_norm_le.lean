-- Prove2me | solution 1 for NUS.MinimalNUS.core_rho_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:52:37.509152+00:00
-- url     : https://prove2.me/submissions/cfbfacc1-bbe8-4bb7-aac9-e85dbfa3b3a1

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_28.hex_c1.Thm_NUS_lin_pi_decomp
import Theorems.hex_12.hex_fd.Thm_NUS_MinimalNUS_sum_abs_rho_le_four
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp


set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ))
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) (M : ℤ) (hM : 0 ≤ M)
    (hb : ∀ i : Fin n,
      ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ M)
    (t : Sym2 (Fin n)) :
    ∑ k, |b.repr (Submodule.Quotient.mk (S.rho P t)) k| ≤ 4 * M := by
  classical
  have hdecomp : ∀ k, b.repr (Submodule.Quotient.mk (S.rho P t)) k =
      ∑ i, S.rho P t i * b.repr (Submodule.Quotient.mk (Pi.single i 1)) k := by
    intro k
    exact lin_pi_decomp ((b.coord k).comp Q.mkQ) (S.rho P t)
  calc
    ∑ k, |b.repr (Submodule.Quotient.mk (S.rho P t)) k| =
        ∑ k, |∑ i, S.rho P t i *
          b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hdecomp]
    _ ≤ ∑ k, ∑ i, |S.rho P t i *
          b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |S.rho P t i| *
          (∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [abs_mul]
      rw [Finset.mul_sum]
    _ ≤ ∑ i, |S.rho P t i| * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i, |S.rho P t i|) * M := by rw [Finset.sum_mul]
    _ ≤ 4 * M := mul_le_mul_of_nonneg_right (S.sum_abs_rho_le_four P t) hM
end MinimalNUS
end NUS
