-- Prove2me | solution 1 for DimensionalCollapse.infonce_gradients_and_G_eq_neg_WX
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:08:58.119416+00:00
-- url     : https://prove2.me/submissions/9debced7-2893-4b24-b0c4-7fcfc9c86c91

import Mathlib
import Definitions.hex_a4.hex_83.Def_DimensionalCollapse_Basic

open Matrix Filter Topology

namespace DimensionalCollapse

theorem _root_.solution {N n d : ℕ} :
    (∀ (z z' : Fin N → Fin d → ℝ) (i : Fin N),
      gradZ z z' i = (∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z j - z' i)) +
        ∑ j ∈ Finset.univ.erase i, alpha z z' j i • (z j - z i)) ∧
    (∀ (z z' : Fin N → Fin d → ℝ) (i : Fin N),
      gradZ' z z' i = ∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z' i - z i)) ∧
    (∀ (x x' : Fin N → Fin n → ℝ) (W : Matrix (Fin d) (Fin n) ℝ),
      Gmat x x' W = -(W * Xmat x x' W)) := by
  classical
  have row (i : Fin N) (p : ℝ → ℝ) (q : Fin N → ℝ → ℝ) (P : ℝ) (Q : Fin N → ℝ)
      (hp : HasDerivAt p P 0) (hq : ∀ j, HasDerivAt (q j) (Q j) 0) :
      let Z := fun s => (∑ j ∈ Finset.univ.erase i, Real.exp (q j s)) + Real.exp (p s)
      HasDerivAt (fun s => -Real.log (Real.exp (p s) / Z s))
        (∑ j ∈ Finset.univ.erase i, Real.exp (q j 0) / Z 0 * (Q j - P)) 0 := by
    intro Z
    have hz (s : ℝ) : 0 < Z s := by dsimp [Z]; positivity
    have he : (fun s => -Real.log (Real.exp (p s) / Z s)) = fun s => Real.log (Z s) - p s := by
      funext s
      rw [Real.log_div (Real.exp_ne_zero _) (hz s).ne', Real.log_exp]
      ring
    rw [he]
    have hZ := (HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j _ => (hq j).exp).add hp.exp
    apply ((hZ.log (hz 0).ne').sub hp).congr_deriv
    change ((∑ j ∈ Finset.univ.erase i, Real.exp (q j 0) * Q j) + Real.exp (p 0) * P) / Z 0 - P = _
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [ne_of_gt (hz 0)]
    dsimp [Z]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, add_mul, mul_add]
    ring_nf
    rw [Finset.mul_sum]
  have score (a b : Fin d → ℝ) :
      HasDerivAt (fun s : ℝ => -sqNorm (a + s • b) / 2)
        (-(∑ c, a c * b c)) 0 := by
    have h (c : Fin d) := (((hasDerivAt_id (0:ℝ)).mul_const (b c)).const_add (a c)).pow 2
    have H := ((HasDerivAt.fun_sum (u := Finset.univ) fun c _ => h c).neg).div_const 2
    apply H.congr_deriv
    simp only [id_eq, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
    rw [neg_div, neg_inj, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have directional (z z' v v' : Fin N → Fin d → ℝ) :
      HasDerivAt (fun s : ℝ => infoNCE (z + s • v) (z' + s • v'))
        (∑ i, ∑ j ∈ Finset.univ.erase i, alpha z z' i j *
          ((∑ c, (z i c - z' i c) * (v i c - v' i c)) -
           ∑ c, (z i c - z j c) * (v i c - v j c))) 0 := by
    have sc (a b u w : Fin d → ℝ) :
        HasDerivAt (fun s : ℝ => -sqNorm ((a + s • u) - (b + s • w)) / 2)
          (-(∑ c, (a c - b c) * (u c - w c))) 0 := by
      convert score (a-b) (u-w) using 1
      funext s
      rw [smul_sub]
      congr 2 <;> abel
      rfl
    unfold infoNCE
    simp_rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    have H := row i _ _ _ _ (sc (z i) (z' i) (v i) (v' i))
      (fun j => sc (z i) (z j) (v i) (v j))
    apply H.congr_deriv
    apply Finset.sum_congr rfl
    intro j hj
    simp [alpha, Finset.ne_of_mem_erase hj, partitionZ, sub_neg_eq_add, add_comm]
    exact Or.inl (by ring)
  have gz (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
      gradZ z z' i = (∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z j - z' i)) +
        ∑ j ∈ Finset.univ.erase i, alpha z z' j i • (z j - z i) := by
    funext c
    let v : Fin N → Fin d → ℝ := Pi.single i (Pi.single c 1)
    have H := (directional z z' v 0).deriv
    unfold gradZ
    have e (s : ℝ) : Function.update z i (z i + s • Pi.single c 1) = z + s • v := by
      funext j
      by_cases h : j = i <;> simp [v, h, Function.update_of_ne]
    simp_rw [e]
    simp only [smul_zero, add_zero] at H
    rw [H]

    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.ne_of_mem_erase hj
      simp [v, Pi.single_apply, h, mul_ite, sub_ite]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.ne_of_mem_erase hj
      rw [Finset.sum_eq_single i]
      · simp [v, Pi.single_apply, h, mul_ite, sub_ite]
      · intro l hl hli
        simp [v, Pi.single_apply, h, hli]
      · simp [Finset.mem_erase, h.symm]
  have gzp (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
      gradZ' z z' i = ∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z' i - z i) := by
      funext c
      let v : Fin N → Fin d → ℝ := Pi.single i (Pi.single c 1)
      have H := (directional z z' 0 v).deriv
      unfold gradZ'
      have e (s : ℝ) : Function.update z' i (z' i + s • Pi.single c 1) = z' + s • v := by
        funext j
        by_cases h : j = i <;> simp [v, h, Function.update_of_ne]
      simp_rw [e]
      simp only [smul_zero, add_zero] at H
      rw [H]
      simp [v, Pi.single_apply, Finset.sum_apply, ite_apply, mul_ite, sub_ite, ite_sub]
  have xd_Z_pos {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) : 0 < partitionZ z z' i := by
    unfold partitionZ
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ.erase i) =>
      (Real.exp_pos (-sqNorm (z i - z j) / 2)).le)
    have := Real.exp_pos (-sqNorm (z i - z' i) / 2)
    linarith

  have xd_row {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
      ∑ j ∈ Finset.univ.erase i, alpha z z' i j = 1 - alpha z z' i i := by
    have hZ := xd_Z_pos z z' i
    have e : ∀ j ∈ Finset.univ.erase i, alpha z z' i j =
        Real.exp (-sqNorm (z i - z j) / 2) / partitionZ z z' i := by
      intro j hj
      unfold alpha; rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl e, ← Finset.sum_div]
    unfold alpha; rw [if_pos rfl]
    field_simp
    unfold partitionZ; ring

  refine ⟨gz, gzp, ?_⟩
  intro x x' W
  let A := alpha (embed W x) (embed W x')
  let P (i : Fin N) := (∑ j ∈ Finset.univ.erase i, A i j • (x j - x' i)) +
        ∑ j ∈ Finset.univ.erase i, A j i • (x j - x i)
  let Q (i : Fin N) := (1 - A i i) • (x' i - x i)
  have gp (i : Fin N) : W.mulVecLin (P i) = gradZ (embed W x) (embed W x') i := by
    rw [gz]
    simp only [P, map_add, map_sum, map_smul, map_sub, A, embed, Matrix.mulVecLin_apply]
  have gq (i : Fin N) : W.mulVecLin (Q i) = gradZ' (embed W x) (embed W x') i := by
    rw [gzp, ← Finset.sum_smul, xd_row]
    simp only [Q, map_smul, map_sub, A, embed, Matrix.mulVecLin_apply]
  ext a b
  let col := ∑ i, (x i b • P i + x' i b • Q i)
  have hx : (fun l => Xmat x x' W l b) = -col := by
    funext l
    change (∑ i, _) - (∑ i, _) = -((∑ i, (x i b • P i + x' i b • Q i)) l)
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have negP : -(P i l) =
        (∑ j ∈ Finset.univ.erase i, A i j * (x' i l - x j l)) +
        ∑ j ∈ Finset.univ.erase i, A j i * (x i l - x j l) := by
      simp only [P, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        neg_add, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
    change _ * x i b - (1 - A i i) * (x' i l - x i l) * x' i b =
      -(x i b * P i l + x' i b * Q i l)
    rw [← negP]
    change _ = -(x i b * P i l + x' i b * ((1 - A i i) * (x' i l - x i l)))
    ring
  change _ = -(W.mulVecLin (fun l => Xmat x x' W l b) a)
  rw [hx, map_neg, Pi.neg_apply, neg_neg]
  simp only [col, map_sum, map_add, map_smul, gp, gq, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Gmat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

end DimensionalCollapse
