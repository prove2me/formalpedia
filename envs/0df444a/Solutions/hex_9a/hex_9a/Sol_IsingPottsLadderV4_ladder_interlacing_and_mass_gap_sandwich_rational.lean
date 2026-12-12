-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_interlacing_and_mass_gap_sandwich_rational
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:48:25.702582+00:00
-- url     : https://prove2.me/submissions/30c76cb7-f8af-4183-83b6-2ecbc607870c

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution
    (xn xd yn yd : Int) (hxd : 0 < xd) (hx : xd < xn) (hyn : 0 < yn) (hyd : 0 < yd) :
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    let d1  := yn * (xn * xn + xd * xd)
    let d2  := yd * (xn * xn + xd * xd)
    let hiCand := yn * (xn + xd) * (xn + xd)
    -- 1. Universal for ALL K_perp ∈ R (any yn > 0, yd > 0):
    d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
    0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
    pEvenHom xn xd yn yd mu1 = -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu1 < 0 ∧
    pEvenHom xn xd yn yd mu2 = -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu2 < 0 ∧
    -- 2. For K_perp >= 0 (yd <= yn): exact odd ordering & mass-gap sandwich
    (yd ≤ yn →
      mu2 ≤ mu1 ∧
      pEvenHom xn xd yn yd d1 = -4 * xn * xn * xd * xd * yn * yd ∧
      pEvenHom xn xd yn yd d1 < 0 ∧
      pEvenHom xn xd yn yd hiCand = 2 * xn * xd * yn * (yn - yd) * (xn + xd) * (xn + xd) ∧
      0 ≤ pEvenHom xn xd yn yd hiCand ∧
      d1 + d2 ≤ 2 * hiCand) := by
  intro mu1 mu2 d1 d2 hiCand
  have hxn : 0 < xn := by omega
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  have hxn2 : 0 < xn * xn := Int.mul_pos hxn hxn
  have hdiff : 0 < xn * xn - xd * xd := by
    have hm := Int.mul_pos (by omega : 0 < xn - xd) (by omega : 0 < xn + xd)
    have hid : xn * xn - xd * xd = (xn - xd) * (xn + xd) := by grind
    omega
  have hdet_eq : d1 * d2 - 4 * xn * xn * xd * xd * yn * yd =
      yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) := by
    dsimp only [d1, d2]; grind
  have hdet_pos : 0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd := by
    rw [hdet_eq]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos hyn hyd) hdiff) hdiff
  have hmu1_eq : pEvenHom xn xd yn yd mu1 = -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) := by
    dsimp only [pEvenHom, mu1]; grind
  have hmu1_neg : pEvenHom xn xd yn yd mu1 < 0 := by
    rw [hmu1_eq]
    have hp : 0 < 2 * yn * (yn + yd) * (xd * xd) * (xn * xn - xd * xd) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hyn) (by omega)) hxd2) hdiff
    have hneg : -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) =
        -(2 * yn * (yn + yd) * (xd * xd) * (xn * xn - xd * xd)) := by grind
    omega
  have hmu2_eq : pEvenHom xn xd yn yd mu2 = -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) := by
    dsimp only [pEvenHom, mu2]; grind
  have hmu2_neg : pEvenHom xn xd yn yd mu2 < 0 := by
    rw [hmu2_eq]
    have hp : 0 < 2 * yd * (yn + yd) * (xd * xd) * (xn * xn - xd * xd) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hyd) (by omega)) hxd2) hdiff
    have hneg : -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) =
        -(2 * yd * (yn + yd) * (xd * xd) * (xn * xn - xd * xd)) := by grind
    omega
  refine ⟨hdet_eq, hdet_pos, hmu1_eq, hmu1_neg, hmu2_eq, hmu2_neg, ?_⟩
  intro hy
  have hmu_ord : mu2 ≤ mu1 := Int.mul_le_mul_of_nonneg_right hy (by omega)
  have hd1_eq : pEvenHom xn xd yn yd d1 = -4 * xn * xn * xd * xd * yn * yd := by
    dsimp only [pEvenHom, d1]; grind
  have hd1_neg : pEvenHom xn xd yn yd d1 < 0 := by
    rw [hd1_eq]
    have hp : 0 < 4 * (xn * xn) * (xd * xd) * yn * yd :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hxn2) hxd2) hyn) hyd
    have hneg : -4 * xn * xn * xd * xd * yn * yd = -(4 * (xn * xn) * (xd * xd) * yn * yd) := by grind
    omega
  have hhi_eq : pEvenHom xn xd yn yd hiCand = 2 * xn * xd * yn * (yn - yd) * (xn + xd) * (xn + xd) := by
    dsimp only [pEvenHom, hiCand]; grind
  have hhi_nn : 0 ≤ pEvenHom xn xd yn yd hiCand := by
    rw [hhi_eq]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hright : d1 + d2 ≤ 2 * hiCand := by
    have hdiff_r : 2 * hiCand - (d1 + d2) = (yn - yd) * (xn * xn + xd * xd) + 4 * yn * xn * xd := by
      dsimp only [hiCand, d1, d2]; grind
    have h1 : 0 ≤ (yn - yd) * (xn * xn + xd * xd) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 4 * yn * xn * xd := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    omega
  exact ⟨hmu_ord, hd1_eq, hd1_neg, hhi_eq, hhi_nn, hright⟩
