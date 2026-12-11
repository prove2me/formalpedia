-- Prove2me | solution 2 for Airr_9FWRP4.naive_block_amplification_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:27:19.668948+00:00
-- url     : https://prove2.me/submissions/485a7fb1-95f1-480e-bae6-2795a50e4e91

import Theorems.hex_24.hex_c7.Thm_Airr_9FWRP4_nat_add_mul_c

open Airr_9FWRP4

theorem solution (D E Delta : Nat) :
    (D + E) * (D + Delta) = (D + Delta + E) * D + E * Delta := by
  have hL1 : (D + E) * (D + Delta) = (D + E) * D + (D + E) * Delta :=
    Nat.mul_add (D + E) D Delta
  have hL2 : (D + E) * D = D * D + E * D := nat_add_mul_c D E D
  have hL3 : (D + E) * Delta = D * Delta + E * Delta := nat_add_mul_c D E Delta
  have hR1 : (D + Delta + E) * D = (D + Delta) * D + E * D := nat_add_mul_c (D + Delta) E D
  have hR2 : (D + Delta) * D = D * D + Delta * D := nat_add_mul_c D Delta D
  have hDc : Delta * D = D * Delta := Nat.mul_comm Delta D
  have hL : (D + E) * (D + Delta) = (D * D + E * D) + (D * Delta + E * Delta) :=
    Eq.trans hL1 (hL2 ▸ hL3 ▸ rfl)
  have hR : (D + Delta + E) * D + E * Delta = ((D * D + D * Delta) + E * D) + E * Delta :=
    hR1 ▸ hR2 ▸ hDc ▸ rfl
  have hA1 : (D * D + E * D) + (D * Delta + E * Delta) =
      ((D * D + E * D) + D * Delta) + E * Delta :=
    (Nat.add_assoc (D * D + E * D) (D * Delta) (E * Delta)).symm
  have hA2 : (D * D + E * D) + D * Delta = D * D + (E * D + D * Delta) :=
    Nat.add_assoc (D * D) (E * D) (D * Delta)
  have hA3 : E * D + D * Delta = D * Delta + E * D := Nat.add_comm (E * D) (D * Delta)
  have hA4 : D * D + (D * Delta + E * D) = (D * D + D * Delta) + E * D :=
    (Nat.add_assoc (D * D) (D * Delta) (E * D)).symm
  have hMid : (D * D + E * D) + D * Delta = (D * D + D * Delta) + E * D :=
    Eq.trans hA2 (Eq.trans (hA3 ▸ rfl) hA4)
  exact Eq.trans hL (Eq.trans hA1 (Eq.trans (hMid ▸ rfl) hR.symm))
