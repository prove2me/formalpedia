-- Prove2me | solution 2 for IsingPottsLadderV4.os_multitime_factorization_and_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:44:48.887539+00:00
-- url     : https://prove2.me/submissions/201d6b49-9f88-4aaa-aa44-cff0b2ff5d50

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_b7.hex_00.Thm_IsingPottsLadderV4_sq_nonneg
import Theorems.hex_c3.hex_5a.Thm_IsingPottsLadderV4_sumFin_double_factor

open IsingPottsLadderV4

theorem solution (Wplus F G : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true ∧
    0 ≤ osPairing Wplus F F M := by
  have hfac : osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true := by
    unfold osPairing osBoundaryProj
    rw [sumFin_double_factor, sumFin_double_factor]
  have hpos : 0 ≤ osPairing Wplus F F M := by
    unfold osPairing
    rw [sumFin_double_factor, sumFin_double_factor]
    have h0 := sq_nonneg (sumFin (fun i => F false i * Wplus false i) M)
    have h1 := sq_nonneg (sumFin (fun i => F true i * Wplus true i) M)
    omega
  exact ⟨hfac, hpos⟩
