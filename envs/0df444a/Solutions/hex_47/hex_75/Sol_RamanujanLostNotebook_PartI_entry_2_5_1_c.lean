-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_5_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:13:51.790281+00:00
-- url     : https://prove2.me/submissions/e6765083-3d8d-4265-92b5-18d94c437a61

import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_5_1_c`

Title: Theta and eta quotient identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 76.
Follows from: only in part, from `RNotes.PartI.Chapter02.Entry_2_5_1.part03`. Entry 2.5.1(iii): rnote `part03` proves psi(q)/(sqrt q * psi(q^5)) = s1/t1^3 for real 0<q<1. Confidence high on the mathematics; complex domain not covered.
Difference: the node is a complex-variable statement (`z : ℂ`, `z.re < 0`, `q = Complex.exp z`, `q^(1/6) = Complex.exp (z / 6)`); the rnote theorem is for real `0 < q < 1` only (positive real rpow), so the complex half of the node is not covered
Difference: platform `thetaPhi` is the `tsum` over ℤ of `q ^ (n.natAbs ^ 2)` while rnote `phi x = qPochR (-x) (-x) / qPochR x (-x)` is a real product (equality is the Jacobi triple product, not checked here); platform `thetaChi (-x) = qPochInf x (x ^ 2)` and `eulerF q = qPochInf q q` are complex `tprod`s, rnote `chi`/`f` are real `qPochR` products (`RRThetaBridge.qPochR_cast` style cast needed); platform `thetaPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2)` is a series
while rnote `psi x = qPochR (x^2) (x^2) / qPochR x (x^2)` is a product
Difference: extra nonvanishing conjuncts as in (i)/(ii) (including `exp (z/2) * thetaPsi (q0 ^ 5) ≠ 0` and `ch02T1 z ^ 3 ≠ 0`)
Difference: node uses `exp (z / 2)` where rnote uses `Real.sqrt q`
-/
namespace RamanujanLostNotebook.PartI

private theorem entry251c_psi_prod (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) *
        RNotes.qPochhammerInfinity (-q) q := by
  change RNotes.PartI.Chapter12.PF.ramPsi q = _
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q = _
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq

private theorem entry251c_phi_neg_prod (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-q) =
      RNotes.qPochhammerInfinity q q /
        RNotes.qPochhammerInfinity (-q) q := by
  have hp :=
    RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq
  have he : thetaPhi (-q) =
      RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    calc
      thetaPhi (-q) = RNotes.PartI.Chapter11.phi (-q) := by
        unfold thetaPhi RNotes.PartI.Chapter11.phi
        apply tsum_congr
        intro n
        have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
          push_cast
          exact sq_abs n
        rw [← zpow_natCast, hn]
      _ = _ := by
        rw [RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
        rfl
  exact he.trans hp

private theorem entry251c_disk_pow (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (z : ℂ) (hz : z.re < 0) :
    let q0 : ℂ := Complex.exp (z);
    ((Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) ≠ 0 ∧
    (thetaPhi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    ((ch02T1 (z) ^ 3)) ≠ 0 ∧
    (thetaPsi (q0) / (Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) =
      (ch02S1 (z) / (ch02T1 (z) ^ 3)) := by
  dsimp
  let q : ℂ := Complex.exp z
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hz
  have h5 : ‖q ^ 5‖ < 1 := entry251c_disk_pow q hq 5 (by norm_num)
  have h2 : ‖q ^ 2‖ < 1 := entry251c_disk_pow q hq 2 (by norm_num)
  have h10 : ‖q ^ 10‖ < 1 := entry251c_disk_pow q hq 10 (by norm_num)
  have hq5exp : Complex.exp (5 * z) = q ^ 5 := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> ring
  have hroot : Complex.exp (z / 2) = Complex.exp (z / 6) ^ 3 := by
    rw [← Complex.exp_nat_mul]
    congr 1 <;> ring
  have hroot0 : Complex.exp (z / 6) ≠ 0 := Complex.exp_ne_zero _
  let P : ℂ → ℂ → ℂ := RNotes.qPochhammerInfinity
  let A : ℂ := P q (q ^ 2)
  let B : ℂ := P (q ^ 2) (q ^ 2)
  let C : ℂ := P (q ^ 5) (q ^ 10)
  let D : ℂ := P (q ^ 10) (q ^ 10)
  have hA : A ≠ 0 := by
    dsimp [A, P]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq h2
  have hB : B ≠ 0 := by
    dsimp [B, P]
    exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) h2
  have hC : C ≠ 0 := by
    dsimp [C, P]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 5) (q ^ 10) h5 h10
  have hD : D ≠ 0 := by
    dsimp [D, P]
    exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 10) h10
  have hodd : P (-q) q = A⁻¹ := by
    have h := RNotes.PartII.Chapter01.Entry_1_7_14.oddProduct_mul_negProduct q hq
    change A * P (-q) q = 1 at h
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h)
  have hodd5 : P (-(q ^ 5)) (q ^ 5) = C⁻¹ := by
    have h := RNotes.PartII.Chapter01.Entry_1_7_14.oddProduct_mul_negProduct (q ^ 5) h5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at h
    change C * P (-(q ^ 5)) (q ^ 5) = 1 at h
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h)
  have hpsi : thetaPsi q = B / A := by
    have hg := entry251c_psi_prod q hq
    change thetaPsi q = B * P (-q) q at hg
    rw [hodd] at hg
    simpa only [div_eq_mul_inv] using hg
  have hpsi5 : thetaPsi (q ^ 5) = D / C := by
    have hg := entry251c_psi_prod (q ^ 5) h5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hg
    change thetaPsi (q ^ 5) = D * P (-(q ^ 5)) (q ^ 5) at hg
    rw [hodd5] at hg
    simpa only [div_eq_mul_inv] using hg
  have hph : thetaPhi (-q) = A ^ 2 * B := by
    have he := RNotes.qPochhammerInfinity_even_odd q q hq
    rw [show q * q = q ^ 2 by ring] at he
    change P q q = A * B at he
    have hp := entry251c_phi_neg_prod q hq
    change thetaPhi (-q) = P q q / P (-q) q at hp
    rw [he, hodd] at hp
    calc
      thetaPhi (-q) = (A * B) / A⁻¹ := hp
      _ = A ^ 2 * B := by field_simp [hA] <;> ring
  have hph5 : thetaPhi (-(q ^ 5)) = C ^ 2 * D := by
    have he := RNotes.qPochhammerInfinity_even_odd (q ^ 5) (q ^ 5) h5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring,
      show q ^ 5 * q ^ 5 = q ^ 10 by ring] at he
    change P (q ^ 5) (q ^ 5) = C * D at he
    have hp := entry251c_phi_neg_prod (q ^ 5) h5
    change thetaPhi (-(q ^ 5)) = P (q ^ 5) (q ^ 5) / P (-(q ^ 5)) (q ^ 5) at hp
    rw [he, hodd5] at hp
    calc
      thetaPhi (-(q ^ 5)) = (C * D) / C⁻¹ := hp
      _ = C ^ 2 * D := by field_simp [hC] <;> ring
  have hchi : thetaChi (-q) = A := by
    simp only [thetaChi, neg_neg, neg_sq]
    rfl
  have hchi5 : thetaChi (-(q ^ 5)) = C := by
    simp only [thetaChi, neg_neg, neg_sq]
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring]
    rfl
  have hT : ch02T1 z = Complex.exp (z / 6) * A / C := by
    unfold ch02T1
    rw [hq5exp]
    change Complex.exp (z / 6) * thetaChi (-q) /
      thetaChi (-(q ^ 5)) = Complex.exp (z / 6) * A / C
    rw [hchi, hchi5]
  have hS : ch02S1 z = A ^ 2 * B / (C ^ 2 * D) := by
    rw [ch02S1, hq5exp]
    change thetaPhi (-q) / thetaPhi (-(q ^ 5)) = _
    rw [hph, hph5]
  have hTne : ch02T1 z ≠ 0 := by
    rw [hT]
    exact div_ne_zero (mul_ne_zero hroot0 hA) hC
  have hpsine : thetaPsi (q ^ 5) ≠ 0 := by
    rw [hpsi5]
    exact div_ne_zero hD hC
  refine ⟨?_, ?_, ?_, pow_ne_zero _ hTne, ?_⟩
  · change Complex.exp (z / 2) * thetaPsi (q ^ 5) ≠ 0
    exact mul_ne_zero (Complex.exp_ne_zero _) hpsine
  · rw [hq5exp]
    rw [hph5]
    exact mul_ne_zero (pow_ne_zero _ hC) hD
  · rw [hq5exp, hchi5]
    exact hC
  · change thetaPsi q / (Complex.exp (z / 2) * thetaPsi (q ^ 5)) =
        ch02S1 z / ch02T1 z ^ 3
    rw [hpsi, hpsi5, hroot, hS, hT]
    field_simp [hroot0, hA, hB, hC, hD] <;> ring
