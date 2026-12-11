-- Prove2me | solution 2 for HeisenbergDavenport.s2Word_prod_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:09:38.866854+00:00
-- url     : https://prove2.me/submissions/25dd6c50-02fd-4f07-9596-923fdaad879e

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_b0.hex_44.Thm_HeisenbergDavenport_hmul_one_right
import Theorems.hex_ae.hex_45.Thm_HeisenbergDavenport_hpow_formula
import Theorems.hex_93.hex_57.Thm_HeisenbergDavenport_hprod_append
import Theorems.hex_63.hex_dc.Thm_HeisenbergDavenport_hprod_replicate

open HeisenbergDavenport

theorem solution (k : Nat) (hk : 1 ≤ k) :
    HEqMod k (hprod k (s2Word k)) hone := by
  unfold s2Word
  simp only [hprod_append, hprod_replicate, hpow_formula, hprod, hmul_one_right]
  have h2k : ((2 * k : Nat) : Int) = 2 * (k : Int) := by omega
  have h2km1 : ((2 * k - 1 : Nat) : Int) = 2 * (k : Int) - 1 := by omega
  unfold hmul det2 hxElem hyElem hxzElem hyzElem hx2zElem
  simp only [h2k, h2km1, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add]
  unfold HEqMod hmod hone
  simp only [HElem.mk.injEq]
  have hx_eq : 2 * (k : Int) + 2 + 2 * (k : Int) = pInt k * 2 := by unfold pInt; omega
  have hy_eq : 1 + (2 * (k : Int) - 1) + 1 = pInt k := by unfold pInt; omega
  have ha_eq :
      2 * (k : Int) + inv2 k * (0 - 1 * (2 * (k : Int))) + 1 + inv2 k * (0 - 1 * 2) +
        inv2 k * ((2 * (k : Int) + 2) * (2 * (k : Int) - 1)) + 1 +
        inv2 k * (2 * (k : Int) + 2) +
        inv2 k * (0 - (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int))) = 0 := by
    let kk : Int := (k : Int) * (k : Int)
    have h4k : 2 * (k : Int) * (2 * (k : Int)) = 4 * kk := by
      dsimp [kk]
      rw [Int.mul_assoc 2 (k : Int), Int.mul_comm (k : Int) (2 * (k : Int))]
      rw [Int.mul_assoc 2 (k : Int), ← Int.mul_assoc 2 2]
      omega
    have hp1 : (2 * (k : Int) + 2) * (2 * (k : Int) - 1) = 4 * kk + 2 * (k : Int) - 2 := by
      simp only [Int.add_mul, Int.mul_sub]
      rw [h4k]; omega
    have hp2 : (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int)) = 4 * kk + 2 * (k : Int) := by
      have hy1 : 1 + (2 * (k : Int) - 1) + 1 = 2 * (k : Int) + 1 := by omega
      rw [hy1, Int.add_mul, Int.one_mul, h4k]
    have hcoeff :
        (0 - 1 * (2 * (k : Int))) + (0 - 1 * 2) + (2 * (k : Int) + 2) * (2 * (k : Int) - 1) +
          (2 * (k : Int) + 2) + (0 - (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int))) = -2 := by
      rw [hp1, hp2]; omega
    have hfactor :
        2 * (k : Int) + inv2 k * (0 - 1 * (2 * (k : Int))) + 1 + inv2 k * (0 - 1 * 2) +
          inv2 k * ((2 * (k : Int) + 2) * (2 * (k : Int) - 1)) + 1 +
          inv2 k * (2 * (k : Int) + 2) +
          inv2 k * (0 - (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int))) =
        inv2 k * ((0 - 1 * (2 * (k : Int))) + (0 - 1 * 2) +
          (2 * (k : Int) + 2) * (2 * (k : Int) - 1) + (2 * (k : Int) + 2) +
          (0 - (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int)))) + (2 * (k : Int) + 2) := by
      simp only [Int.mul_add]; omega
    rw [hfactor, hcoeff]
    unfold inv2; omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [Int.add_assoc] using (by rw [hx_eq, Int.mul_emod_right, Int.zero_emod] : (2 * (k : Int) + 2 + 2 * (k : Int)) % pInt k = 0 % pInt k)
  · simpa [Int.add_assoc] using (by rw [hy_eq, Int.emod_self, Int.zero_emod] : (1 + (2 * (k : Int) - 1) + 1) % pInt k = 0 % pInt k)
  · simpa [Int.add_assoc] using (by rw [ha_eq, Int.zero_emod] : (2 * (k : Int) + inv2 k * (0 - 1 * (2 * (k : Int))) + 1 + inv2 k * (0 - 1 * 2) + inv2 k * ((2 * (k : Int) + 2) * (2 * (k : Int) - 1)) + 1 + inv2 k * (2 * (k : Int) + 2) + inv2 k * (0 - (1 + (2 * (k : Int) - 1) + 1) * (2 * (k : Int)))) % pInt k = 0 % pInt k)
