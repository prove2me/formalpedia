-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_2_p08
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T22:29:13.886624+00:00
-- url     : https://prove2.me/submissions/f477203a-b194-47d9-a080-794c4e2b01a3

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_2_p08`

Title: U2, V2 dissection component 8.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, unnumbered product.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

private theorem e192p08_psi_platform (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  congr 1

private theorem e192p08_psi_theta (z : ℂ) :
    thetaPsi z = RNotes.ramanujanTheta (z ^ 3) z := by
  calc
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z :=
      e192p08_psi_platform z
    _ = RNotes.ramanujanTheta (z ^ 3) z :=
      RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_theta z

private theorem e192p08_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((ramanujanTheta (((q : ℂ) ^ 2)) (((q : ℂ) ^ 3))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 3) * (thetaPsi (((q : ℂ) ^ 5))))) * ((ramanujanTheta ((q : ℂ)) (((q : ℂ) ^ 4))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 2) * (thetaPsi (((q : ℂ) ^ 5)))))) = ((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2) - 1) := by
  let z : ℂ := (q : ℂ)
  let r : ℂ := Complex.exp ((Real.log q : ℂ) / 5)
  let s : ℂ := Complex.exp ((Real.log q : ℂ) / 2)
  let A : ℂ := ramanujanTheta (z ^ 2) (z ^ 3)
  let B : ℂ := ramanujanTheta z (z ^ 4)
  let C : ℂ := thetaPsi (z ^ 5)
  let D : ℂ := thetaPsi z
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1
  have hz5 : ‖z ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hr0 : r ≠ 0 := by
    dsimp [r]
    exact Complex.exp_ne_zero _
  have hs0 : s ≠ 0 := by
    dsimp [s]
    exact Complex.exp_ne_zero _
  have hr5 : r ^ 5 = z := by
    dsimp [r, z]
    rw [← Complex.exp_nat_mul]
    have hmul :
        (5 : ℂ) * ((Real.log q : ℂ) / 5) =
          (Real.log q : ℂ) := by ring
    norm_num at hmul ⊢
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log h0]
  have hs2 : s ^ 2 = z := by
    dsimp [s, z]
    rw [← Complex.exp_nat_mul]
    have hmul :
        (2 : ℂ) * ((Real.log q : ℂ) / 2) =
          (Real.log q : ℂ) := by ring
    norm_num at hmul ⊢
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log h0]
  have hC : C ≠ 0 := by
    dsimp [C]
    rw [e192p08_psi_platform]
    exact RNotes.PartII.Chapter04.Entry_4_2_6.psi_ne_zero
      (z ^ 5) hz5
  have htri :=
    RNotes.PartI.Chapter02.RRClassInvariantCore.triangular_dissection z hz
  rw [← e192p08_psi_theta z, ← e192p08_psi_theta (z ^ 5),
    ← e192p08_theta z (z ^ 4),
    ← e192p08_theta (z ^ 2) (z ^ 3)] at htri
  have hcore : A * B = D ^ 2 - z * C ^ 2 := by
    change ramanujanTheta (z ^ 2) (z ^ 3) *
        ramanujanTheta z (z ^ 4) =
      thetaPsi z ^ 2 - z * thetaPsi (z ^ 5) ^ 2
    calc
      _ = ramanujanTheta z (z ^ 4) *
          ramanujanTheta (z ^ 2) (z ^ 3) := by ring
      _ = _ := htri.symm
  change (A / (r ^ 3 * C)) * (B / (r ^ 2 * C)) =
    (D / (s * C)) ^ 2 - 1
  calc
    (A / (r ^ 3 * C)) * (B / (r ^ 2 * C)) =
        (A * B) / (r ^ 5 * C ^ 2) := by
      field_simp [hr0, hC] <;> ring
    _ = (D ^ 2 - z * C ^ 2) / (z * C ^ 2) := by
      rw [hcore, hr5]
    _ = (D ^ 2 - s ^ 2 * C ^ 2) / (s ^ 2 * C ^ 2) := by
      rw [hs2]
    _ = (D / (s * C)) ^ 2 - 1 := by
      field_simp [hs0, hC] <;> ring
