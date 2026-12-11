-- Prove2me | solution 1 for ModPHammingCapacity.antipodal_odd_walsh_character_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:19:55.129477+00:00
-- url     : https://prove2.me/submissions/86900bab-6a52-4c9c-9a25-70972b0380c4

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_dc.hex_e8.Thm_ModPHammingCapacity_odd_cancel_two_mod
import Theorems.hex_7b.hex_ee.Thm_ModPHammingCapacity_sumBoolVec_bitCompl
import Theorems.hex_b0.hex_b0.Thm_ModPHammingCapacity_sumBoolVec_mod_eq
import Theorems.hex_65.hex_01.Thm_ModPHammingCapacity_sumBoolVec_mul_left
import Theorems.hex_6d.hex_cd.Thm_ModPHammingCapacity_walshSign_bitCompl

open ModPHammingCapacity

theorem solution (n p : Nat) (hp_odd : p % 2 = 1)
    (f : (Fin n → Bool) → Int)
    (hanti : ∀ x : Fin n → Bool, f (bitComplVec x) % (p : Int) = f x % (p : Int))
    (u : Fin n → Bool) (hu_odd : hamWeightVec u % 2 = 1) :
    walshTransform f u % (p : Int) = 0 := by
  have hreidx : walshTransform f u = sumBoolVec (fun x => f (bitComplVec x) * walshSign u (bitComplVec x)) :=
    (sumBoolVec_bitCompl (fun x => f x * walshSign u x)).symm
  have hpt : ∀ x, (f (bitComplVec x) * walshSign u (bitComplVec x)) % (p : Int) =
                  ((-1 : Int) * (f x * walshSign u x)) % (p : Int) := by
    intro x
    rw [walshSign_bitCompl u x]
    have hne0 : hamWeightVec u % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [Int.mul_emod, hanti x, ← Int.mul_emod]
    have hassoc : f x * (-1 * walshSign u x) = -1 * (f x * walshSign u x) := by
      rw [← Int.mul_assoc, Int.mul_comm (f x) (-1), Int.mul_assoc]
    rw [hassoc]
  have hneg_mod : walshTransform f u % (p : Int) = (-walshTransform f u) % (p : Int) := by
    calc walshTransform f u % (p : Int)
        = sumBoolVec (fun x => f (bitComplVec x) * walshSign u (bitComplVec x)) % (p : Int) := by
            rw [hreidx]
      _ = sumBoolVec (fun x => (-1 : Int) * (f x * walshSign u x)) % (p : Int) :=
            sumBoolVec_mod_eq _ _ hpt
      _ = ((-1 : Int) * walshTransform f u) % (p : Int) := by
            rw [sumBoolVec_mul_left (-1 : Int)]; rfl
      _ = (-walshTransform f u) % (p : Int) := by
            have : (-1 : Int) * walshTransform f u = -walshTransform f u := by omega
            rw [this]
  have h2s : (walshTransform f u + walshTransform f u) % (p : Int) = 0 := by
    calc (walshTransform f u + walshTransform f u) % (p : Int)
        = (walshTransform f u % (p : Int) + walshTransform f u % (p : Int)) % (p : Int) :=
            Int.add_emod ..
      _ = (walshTransform f u % (p : Int) + (-walshTransform f u) % (p : Int)) % (p : Int) := by
            rw [← hneg_mod]
      _ = (walshTransform f u + (-walshTransform f u)) % (p : Int) := (Int.add_emod ..).symm
      _ = 0 := by rw [Int.add_right_neg, Int.zero_emod]
  exact odd_cancel_two_mod p hp_odd (walshTransform f u) h2s
