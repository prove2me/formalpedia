-- Prove2me | solution 2 for WignerMomentMagic.T21_infinite_odd_D_blind_spot_family
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:46:17.908172+00:00
-- url     : https://prove2.me/submissions/bc7e809f-0b65-4547-9099-222829f8b53b

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (D : Nat) (hD : 3 ≤ D) :
    (43 * D + 21) * (43 * D + 21) < (275 * D + 237) * (8 * D) ∧
    (43 * D + 21) * (43 * D + 21) * (43 * D + 21) < (2089 * D + 2007) * (64 * D * D) ∧
    0 < 81 * (D - 1) := by
  cases Nat.decLe 7 D with
  | isFalse hlt =>
    match D with
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 0 | 1 | 2 | _ + 7 => omega
  | isTrue h7 =>
    have h46 : 43 * D + 21 ≤ 46 * D := by omega
    have hD1 : 1 ≤ D := by omega
    have hD2 : 1 ≤ D * D := Nat.mul_le_mul hD1 hD1
    have hD3 : 1 ≤ D * D * D := Nat.mul_le_mul hD2 hD1
    have h1 : (43 * D + 21) * (43 * D + 21) < (275 * D + 237) * (8 * D) := by
      have ha : (43 * D + 21) * (43 * D + 21) ≤ 46 * D * (46 * D) := Nat.mul_le_mul h46 h46
      have hb : 46 * D * (46 * D) = 2116 * (D * D) := by
        rw [← Nat.mul_assoc (46 * D) 46 D, Nat.mul_assoc 46 D 46, Nat.mul_comm D 46,
            ← Nat.mul_assoc 46 46 D, Nat.mul_assoc 2116 D D]
      have hc : 275 * D * (8 * D) ≤ (275 * D + 237) * (8 * D) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hd : 275 * D * (8 * D) = 2200 * (D * D) := by
        rw [← Nat.mul_assoc (275 * D) 8 D, Nat.mul_assoc 275 D 8, Nat.mul_comm D 8,
            ← Nat.mul_assoc 275 8 D, Nat.mul_assoc 2200 D D]
      rw [hb] at ha; rw [hd] at hc
      omega
    have h2 : (43 * D + 21) * (43 * D + 21) * (43 * D + 21) < (2089 * D + 2007) * (64 * D * D) := by
      have ha : (43 * D + 21) * (43 * D + 21) * (43 * D + 21) ≤ 46 * D * (46 * D) * (46 * D) :=
        Nat.mul_le_mul (Nat.mul_le_mul h46 h46) h46
      have hb : 46 * D * (46 * D) * (46 * D) = 97336 * (D * D * D) := by
        have s2 : 46 * D * (46 * D) = 2116 * (D * D) := by
          rw [← Nat.mul_assoc (46 * D) 46 D, Nat.mul_assoc 46 D 46, Nat.mul_comm D 46,
              ← Nat.mul_assoc 46 46 D, Nat.mul_assoc 2116 D D]
        rw [s2, ← Nat.mul_assoc (2116 * (D * D)) 46 D, Nat.mul_assoc 2116 (D * D) 46,
            Nat.mul_comm (D * D) 46, ← Nat.mul_assoc 2116 46 (D * D), Nat.mul_assoc 97336 (D * D) D]
      have hc : 2089 * D * (64 * D * D) ≤ (2089 * D + 2007) * (64 * D * D) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hd : 2089 * D * (64 * D * D) = 133696 * (D * D * D) := by
        rw [Nat.mul_assoc 64 D D, ← Nat.mul_assoc (2089 * D) 64 (D * D),
            Nat.mul_assoc 2089 D 64, Nat.mul_comm D 64, ← Nat.mul_assoc 2089 64 D,
            Nat.mul_assoc 133696 D (D * D), ← Nat.mul_assoc D D D]
      rw [hb] at ha; rw [hd] at hc
      omega
    exact ⟨h1, h2, by omega⟩
