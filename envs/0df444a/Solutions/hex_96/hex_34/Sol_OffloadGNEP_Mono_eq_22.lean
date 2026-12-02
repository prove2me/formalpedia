-- Prove2me | solution 1 for OffloadGNEP.Mono.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:30.430857+00:00
-- url     : https://prove2.me/submissions/f301291b-19a5-46be-904f-84e46df7715f

import Definitions.hex_ab.hex_e8.Def_OffloadGNEP_Mono_Setting
import Theorems.hex_a8.hex_09.Thm_OffloadGNEP_Mono_eq_20

set_option autoImplicit false
set_option maxHeartbeats 800000

open OffloadGNEP.Mono
open scoped Matrix

private theorem rankTwo_lower {N : ℕ} (v z : Fin N → ℝ) :
    ((∑ i, v i) - Real.sqrt N * eucNorm v) * (∑ i, z i ^ 2) ≤
      2 * (∑ i, z i) * (∑ i, v i * z i) := by
  classical
  by_cases hN : N = 0
  · subst N
    simp [eucNorm]
  let c : ℝ := Real.sqrt N
  let d : ℝ := eucNorm v
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hc2 : c ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = ∑ i, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
  by_cases hd : d = 0
  · have hv0 : v = 0 := by
      funext i
      have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      change v i = 0
      nlinarith [hd2]
    rw [hv0]
    simp [eucNorm]
  have hdp : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hdot : (∑ i, (d - c * v i) * z i) =
      d * (∑ i, z i) - c * (∑ i, v i * z i) := by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq : (∑ i, (d - c * v i) ^ 2) =
      2 * c * d * (c * d - ∑ i, v i) := by
    calc
      (∑ i, (d - c * v i) ^ 2) =
          ∑ i, (d ^ 2 + c ^ 2 * v i ^ 2 - (2 * c * d) * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (N : ℝ) * d ^ 2 + c ^ 2 * (∑ i, v i ^ 2) -
          (2 * c * d) * (∑ i, v i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * c * d * (c * d - ∑ i, v i) := by
        rw [← hc2, ← hd2]
        ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => d - c * v i) z
  rw [hdot, hsq] at hcs
  have hp : 0 ≤ (2 * c * d) *
      (2 * (∑ i, z i) * (∑ i, v i * z i) +
        (c * d - ∑ i, v i) * (∑ i, z i ^ 2)) := by
    nlinarith only [hcs, sq_nonneg (d * (∑ i, z i) + c * (∑ i, v i * z i))]
  have hpos : 0 < 2 * c * d := mul_pos (mul_pos (by norm_num) hc) hdp
  have h := nonneg_of_mul_nonneg_right hp hpos
  change ((∑ i, v i) - c * d) * (∑ i, z i ^ 2) ≤ _
  nlinarith only [h]

private theorem rankTwo_psd {N : ℕ} (v : Fin N → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hb : k * (Real.sqrt N * eucNorm v - ∑ i, v i) ≤ 1) :
    (1 + Eall + k • (Matrix.vecMulVec v ones + Matrix.vecMulVec ones v)).PosSemidef := by
  classical
  let K : Matrix (Fin N) (Fin N) ℝ :=
    1 + Eall + k • (Matrix.vecMulVec v ones + Matrix.vecMulVec ones v)
  change K.PosSemidef
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [K, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Eall,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ones]
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [hij, Ne.symm hij, if_false]
      ring
  · intro z
    have hq : dotProduct z (K.mulVec z) =
        (∑ i, z i ^ 2) + (∑ i, z i) ^ 2 +
          2 * k * (∑ i, z i) * (∑ i, v i * z i) := by
      have he : (Eall : Matrix (Fin N) (Fin N) ℝ) = Matrix.vecMulVec ones ones := by
        ext i j
        simp [Eall, ones, Matrix.vecMulVec_apply]
      dsimp [K]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, he,
        Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
        Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
      simp only [dotProduct, ones, one_mul, mul_one]
      have hz : (∑ i, z i * z i) = ∑ i, z i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hvz : (∑ i, z i * v i) = ∑ i, v i * z i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hz, hvz]
      ring
    have hl := mul_le_mul_of_nonneg_left (rankTwo_lower v z) hk
    have hz : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
    have hb0 : 0 ≤ 1 - k * (Real.sqrt N * eucNorm v - ∑ i, v i) := by linarith
    have hm := mul_nonneg hb0 hz
    simp only [star_trivial]
    rw [hq]
    nlinarith only [hl, hm, sq_nonneg (∑ i, z i)]

theorem solution {N : ℕ} (P : Params N) (hA : P.AssumptionA) (hS : P.Standing)
    (x : Fin N → Tier → ℝ) (hD : 0 < D P x)
    (h22 : 1 / ((P.n : ℝ) * D P x) *
      (Real.sqrt N * eucNorm (xdelta P x) - ∑ u, xdelta P x u) ≤ 1) :
    (Bs P x).PosSemidef := by
  classical
  have hn : 0 < (P.n : ℝ) := by exact_mod_cast hS.1
  have hk : 0 ≤ 1 / ((P.n : ℝ) * D P x) := le_of_lt (one_div_pos.2 (mul_pos hn hD))
  let K : Matrix (Fin N) (Fin N) ℝ :=
    1 + Eall + (1 / ((P.n : ℝ) * D P x)) •
      (Matrix.vecMulVec (xdelta P x) ones + Matrix.vecMulVec ones (xdelta P x))
  have hK : K.PosSemidef := rankTwo_psd (xdelta P x) _ hk h22
  have hcong : (Matrix.vecMulVec P.delta P.delta).hadamard K =
      (Matrix.diagonal P.delta)ᴴ * K * Matrix.diagonal P.delta := by
    ext i j
    simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_assoc, mul_comm, mul_left_comm]
  rw [OffloadGNEP.Mono.eq_20 P hA hS x (ne_of_gt hD)]
  change ((1 / ((P.n : ℝ) * D P x ^ 2)) •
    (Matrix.vecMulVec P.delta P.delta).hadamard K).PosSemidef
  rw [hcong]
  exact (hK.conjTranspose_mul_mul_same (Matrix.diagonal P.delta)).smul
    (le_of_lt (one_div_pos.2 (mul_pos hn (sq_pos_of_pos hD))))

