-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P03.corollary9_expansionSlice
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:54:16.713047+00:00
-- url     : https://prove2.me/submissions/eb9ff5f1-0b00-452c-a629-8b8ef0e50652
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7a.hex_bd.Thm_QAlgorithms_Papers_Independent_Claimed50_P03_lemma5_optimizedSlice
import Theorems.hex_f6.hex_4d.Thm_QAlgorithms_Papers_Independent_Claimed50_P03_lemma7_expansionNorm

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P03
open scoped BigOperators

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.sqrt (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ => ha j
    have hroot : Real.sqrt (a i + ∑ j ∈ s, a j) ≤
        Real.sqrt (a i) + Real.sqrt (∑ j ∈ s, a j) := by
      apply (Real.sqrt_le_iff).2
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt (ha i), Real.sq_sqrt hs,
          mul_nonneg (Real.sqrt_nonneg (a i)) (Real.sqrt_nonneg (∑ j ∈ s, a j))]
    exact hroot.trans (add_le_add_right ih _)

private lemma rootInfluence_le_sliceInfluence {n : ℕ} (m : ℕ)
    (H : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ i : Fin n, Real.sqrt
      (∑ P ∈ Finset.univ.filter (fun P : (Fin n → Fin 4) => pauliWeight P = m ∧ P i ≠ 0),
        coefficient H P ^ 2)) ≤ sliceInfluence m H := by
  classical
  unfold sliceInfluence
  refine Finset.sum_le_sum fun i _ => ?_
  let a (p : Fin 3) :=
    ∑ P ∈ Finset.univ.filter (fun P : (Fin n → Fin 4) =>
      pauliWeight P = m ∧ (P i).val = p.val + 1), coefficient H P ^ 2
  change _ ≤ ∑ p, Real.sqrt (a p)
  have hsplit : (∑ p, a p) =
      ∑ P ∈ Finset.univ.filter (fun P : (Fin n → Fin 4) => pauliWeight P = m ∧ P i ≠ 0),
        coefficient H P ^ 2 := by
    simp only [a, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hw : pauliWeight P = m
    · simp only [hw, true_and]
      by_cases h0 : P i = 0
      · simp [h0]
      · rw [if_pos h0]
        have hv : 0 < (P i).val := Fin.pos_iff_ne_zero.mpr h0
        let p : Fin 3 := ⟨(P i).val - 1, by have := (P i).isLt; omega⟩
        have hp : (P i).val = p.val + 1 := by dsimp [p]; omega
        rw [Finset.sum_eq_single p, if_pos hp]
        · intro b _ hb
          refine if_neg fun he => hb (Fin.ext ?_)
          omega
        · simp
    · simp [hw]
  rw [← hsplit]
  exact sqrt_sum_le_sum_sqrt _ a (fun p => Finset.sum_nonneg fun P _ => sq_nonneg _)

private lemma sliceConstant_nonneg (m : ℕ) : 0 ≤ sliceConstant m := by
  unfold sliceConstant
  exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))

private lemma sliceConstant_succ_le (m : ℕ) (hm : 1 ≤ m) :
    sliceConstant (m + 1) ≤ sliceConstant m := by
  let x : ℝ := m
  let y : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast hm
  have hy : y = x + 1 := by simp [x, y]
  have hy_pos : 0 < y := by linarith
  have hy₂ := hy_pos.le
  have hxy : x ≤ y := by linarith
  have hpow : x ^ (x + 3 / 2) ≤ y ^ (x + 3 / 2) :=
    Real.rpow_le_rpow (by linarith) hxy (by linarith)
  have hs_y : Real.sqrt y ≤ y := (Real.sqrt_le_iff).2 ⟨hy₂, by nlinarith⟩
  have hs6 : 1 ≤ Real.sqrt 6 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    nlinarith [Real.sqrt_nonneg 6]
  have hd : Real.sqrt y * (x ^ (x + 3 / 2) * Real.sqrt 6 ^ m) ≤
      y ^ (y + 3 / 2) * Real.sqrt 6 ^ (m + 1) := by
    have he : y + 3 / 2 = (x + 3 / 2) + 1 := by linarith
    calc
      _ ≤ y * (y ^ (x + 3 / 2) * Real.sqrt 6 ^ m) := by
        gcongr
      _ ≤ _ := by
        have hpow_succ : y ^ (y + 3 / 2) = y ^ (x + 3 / 2) * y := by
          rw [he, Real.rpow_add hy_pos, Real.rpow_one]
        rw [hpow_succ, pow_succ]
        have hlast : 0 ≤ y ^ (x + 3 / 2) * y * Real.sqrt 6 ^ m := by positivity
        calc
          _ = (y ^ (x + 3 / 2) * y * Real.sqrt 6 ^ m) * 1 := by ring
          _ ≤ (y ^ (x + 3 / 2) * y * Real.sqrt 6 ^ m) * Real.sqrt 6 :=
            mul_le_mul_of_nonneg_left hs6 hlast
          _ = _ := by ring
  have hnum : Real.sqrt (2 * ((m + 1).factorial : ℝ)) =
      Real.sqrt (2 * (m.factorial : ℝ)) * Real.sqrt y := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    change 2 * (y * (m.factorial : ℝ)) = _
    ring
  have hdx : 0 < x ^ (x + 3 / 2) * Real.sqrt 6 ^ m := by positivity
  have hdy : 0 < y ^ (y + 3 / 2) * Real.sqrt 6 ^ (m + 1) := by positivity
  unfold sliceConstant
  rw [hnum]
  change _ / (y ^ (y + 3 / 2) * Real.sqrt 6 ^ (m + 1)) ≤
    _ / (x ^ (x + 3 / 2) * Real.sqrt 6 ^ m)
  apply (div_le_div_iff₀ hdy hdx).2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)

private lemma sliceConstant_le_of_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    sliceConstant k ≤ sliceConstant j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (sliceConstant_succ_le k (hj.trans hjk)).trans ih

private lemma bestDegree_le_locality {n : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (k : ℕ) (r : ℝ) (hk : 1 ≤ k) : bestDegree H k r ≤ k := by
  unfold bestDegree
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Classical.choose_spec h).1).2
  · exact hk

theorem solution (n k de q : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hde : 1 ≤ de) (hden : de ≤ n) (ce : ℝ) (hce : 1 ≤ ce)
    (H : (Matrix (Qubits n) (Qubits n) ℂ)) (hH : H.IsHermitian) (hloc : IsLocal k H)
    (hexp : HasExpansion H ce de)
    (hq : bestDegree H k (expansionExponent de) = q + 1) :
    let mass := sliceMass (q + 1) (expansionExponent de) H
    let den := Real.rpow ce (1 / (2 * (de : ℝ)))
    sliceConstant (q + 1) / den * mass ≤ optimizedSliceMean (q := q) H ∧
      sliceConstant k / den * mass ≤ sliceConstant (q + 1) / den * mass := by
  dsimp only
  have hqpos : 1 ≤ q + 1 := by omega
  have hqk : q + 1 ≤ k := hq ▸ bestDegree_le_locality H k (expansionExponent de) hk
  have hden_pos : 0 < Real.rpow ce (1 / (2 * (de : ℝ))) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hmass_nonneg : 0 ≤ sliceMass (q + 1) (expansionExponent de) H := by
    unfold sliceMass
    exact Real.rpow_nonneg (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (abs_nonneg _) _) _
  constructor
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((lemma7_expansionNorm n de (q + 1) hn hde hden hqpos ce hce H hH hexp).trans
        (rootInfluence_le_sliceInfluence (q + 1) H)) (sliceConstant_nonneg _)).trans
      (lemma5_optimizedSlice n k de q hn hk hde hden ce hce H hH hloc hexp hq)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sliceConstant_le_of_le hqpos hqk) hden_pos.le) hmass_nonneg
