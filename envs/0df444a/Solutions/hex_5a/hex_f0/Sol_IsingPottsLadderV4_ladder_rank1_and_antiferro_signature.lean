-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_rank1_and_antiferro_signature
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:48:59.069021+00:00
-- url     : https://prove2.me/submissions/85a75a4f-e541-4876-a724-15279bdafb6a

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution
    (xn xd yn yd s : Int) (hxd : 0 < xd) (hyn : 0 < yn) (hyd : 0 < yd) :
    let d1 := yn * (xn * xn + xd * xd)
    let d2 := yd * (xn * xn + xd * xd)
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    -- 1. Non-vacuous exact rank-1 outer product for ladderEntry 1 s
    (∀ i j : Fin 4, ladderEntry 1 s i j = ladderRank1Vec s i * ladderRank1Vec s j) ∧
    ladderRank1Vec s 2 = 1 ∧
    -- 2. At xn = xd: coupled determinant = 0, odd eigenvalues = 0, trace > 0 (exact rank 1)
    (xn = xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = 0 ∧
      mu1 = 0 ∧ mu2 = 0 ∧ 0 < d1 + d2) ∧
    -- 3. For 0 < xn < xd: coupled determinant > 0, trace > 0, mu1 < 0, mu2 < 0 -> signature (+,+,-,-)
    (0 < xn → xn < xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
      0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
      0 < d1 + d2 ∧
      mu1 < 0 ∧ mu2 < 0) := by
  intro d1 d2 mu1 mu2
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [ladderEntry, ladderRank1Vec]; try grind
  · intro heq
    subst heq
    refine ⟨by dsimp only [d1, d2]; grind, by dsimp only [mu1]; grind, by dsimp only [mu2]; grind, ?_⟩
    have htr : d1 + d2 = (yn + yd) * (xn * xn + xn * xn) := by dsimp only [d1, d2]; grind
    have hp := Int.mul_pos (by omega : 0 < yn + yd) (by omega : 0 < xn * xn + xn * xn)
    omega
  · intro hxn hlt
    have hdet_eq : d1 * d2 - 4 * xn * xn * xd * xd * yn * yd =
        yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) := by
      dsimp only [d1, d2]; grind
    have hba : 0 < xd * xd - xn * xn := by
      have hm := Int.mul_pos (by omega : 0 < xd - xn) (by omega : 0 < xd + xn)
      have hid : xd * xd - xn * xn = (xd - xn) * (xd + xn) := by grind
      omega
    have hd : 0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd := by
      rw [hdet_eq]
      have hp := Int.mul_pos (Int.mul_pos (Int.mul_pos hyn hyd) hba) hba
      have heq : yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) =
          yn * yd * (xd * xd - xn * xn) * (xd * xd - xn * xn) := by grind
      omega
    have htr : 0 < d1 + d2 := by
      have hxn2 : 0 < xn * xn := Int.mul_pos hxn hxn
      have hsum : d1 + d2 = (yn + yd) * (xn * xn + xd * xd) := by dsimp only [d1, d2]; grind
      have hp := Int.mul_pos (by omega : 0 < yn + yd) (by omega : 0 < xn * xn + xd * xd)
      omega
    have hn1 : mu1 < 0 := by
      dsimp only [mu1]
      have hm := Int.mul_pos hyn hba
      have hf : yn * (xn * xn - xd * xd) = -(yn * (xd * xd - xn * xn)) := by grind
      omega
    have hn2 : mu2 < 0 := by
      dsimp only [mu2]
      have hm := Int.mul_pos hyd hba
      have hf : yd * (xn * xn - xd * xd) = -(yd * (xd * xd - xn * xn)) := by grind
      omega
    exact ⟨hdet_eq, hd, htr, hn1, hn2⟩
