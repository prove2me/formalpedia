-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.fact_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:09:50.104576+00:00
-- url     : https://prove2.me/submissions/e3b3fb35-07b1-4246-9a61-883e48fb8613

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound

namespace HiddenIntSDPAux

theorem quad_diff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) ⬝ᵥ
      (M.mulVec (Pi.single i 1 - Pi.single j 1)) = M i i - M i j - M j i + M j j := by
  simp [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct]
  ring

end HiddenIntSDPAux

theorem solution {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) :
    let B := Y - Ystar sig
    (∀ i, B i i = 0) ∧
    (∀ i j, (sig i = sig j → -1 ≤ B i j ∧ B i j ≤ 0) ∧
      (sig i ≠ sig j → 0 ≤ B i j ∧ B i j ≤ 1)) ∧
    (∀ i, (∑ j ∈ Finset.univ.filter (fun j => sig j ≠ sig i), B i j) =
      -(∑ j ∈ Finset.univ.filter (fun j => sig j = sig i), B i j)) ∧
    (∀ a, (∑ i ∈ Finset.univ.filter (fun i => sig i = a),
        ∑ j ∈ Finset.univ.filter (fun j => sig j ≠ a), B i j) =
      -(∑ i ∈ Finset.univ.filter (fun i => sig i = a),
        ∑ j ∈ Finset.univ.filter (fun j => sig j = a), B i j)) ∧
    gamma sig Y = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j) -
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j) ∧
    gamma sig Y / 2 = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j) ∧
    gamma sig Y / 2 = -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j) := by
  classical
  intro B
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  have hBdef : ∀ i j, B i j = Y i j - (if sig i = sig j then (1 : ℝ) else 0) := fun _ _ => rfl
  have hsymY : ∀ i j, Y i j = Y j i := by
    intro i j
    have := hY.2.2.1.isHermitian.apply j i
    simpa using this
  have hY1 : ∀ i j, Y i j ≤ 1 := by
    intro i j
    have h := hY.2.2.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    have hq := HiddenIntSDPAux.quad_diff Y i j
    simp only [star_trivial] at h
    rw [hq, hY.2.1 i, hY.2.1 j, hsymY j i] at h
    linarith
  have hrow : ∀ i, ∑ j, B i j = 0 := by
    intro j
    have h1 : ∑ i, Y j i = n / k := by
      have := congrFun hY.1 j
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ i, (if sig j = sig i then (1 : ℝ) else 0) = n / k := by
      rw [Finset.sum_boole]
      have hb := hbal (sig j)
      have hf : (Finset.univ.filter fun i => sig j = sig i) =
          Finset.univ.filter (fun i => sig i = sig j) := by
        ext i; simp [eq_comm]
      rw [hf, eq_div_iff hk0]
      exact_mod_cast hb
    simp only [hBdef, Finset.sum_sub_distrib, h1, h2, sub_self]
  have h3 : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => sig j ≠ sig i), B i j) =
      -(∑ j ∈ Finset.univ.filter (fun j => sig j = sig i), B i j) := by
    intro i
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => sig j = sig i)
      (fun j => B i j)
    rw [hrow i] at this
    linarith
  have h3' : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j) =
      -(∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j) := by
    intro i
    have e1 : (Finset.univ.filter fun j => sig i ≠ sig j) =
        Finset.univ.filter (fun j => sig j ≠ sig i) := by
      ext j; simp [eq_comm]
    have e2 : (Finset.univ.filter fun j => sig i = sig j) =
        Finset.univ.filter (fun j => sig j = sig i) := by
      ext j; simp [eq_comm]
    rw [e1, e2]
    exact h3 i
  have hsign : ∀ i j, (sig i = sig j → -1 ≤ B i j ∧ B i j ≤ 0) ∧
      (sig i ≠ sig j → 0 ≤ B i j ∧ B i j ≤ 1) := by
    intro i j
    have h0 := hY.2.2.2 i j
    have h1 := hY1 i j
    constructor
    · intro h
      rw [hBdef, if_pos h]
      constructor <;> linarith
    · intro h
      rw [hBdef, if_neg h]
      constructor <;> linarith
  have hgam : gamma sig Y = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j) -
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j) := by
    unfold gamma l1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => sig i = sig j)]
    have a1 : ∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), |(Y - Ystar sig) i j| =
        -∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact abs_of_nonpos ((hsign i j).1 (Finset.mem_filter.mp hj).2).2
    have a2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ sig i = sig j), |(Y - Ystar sig) i j| =
        ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact abs_of_nonneg ((hsign i j).2 (Finset.mem_filter.mp hj).2).1
    rw [a1, a2]
    ring
  have hsum : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), B i j) =
      -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => sig i = sig j), B i j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => h3' i
  refine ⟨?_, hsign, h3, ?_, hgam, ?_, ?_⟩
  · intro i
    rw [hBdef, if_pos rfl, hY.2.1 i, sub_self]
  · intro a
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ha := (Finset.mem_filter.mp hi).2
    rw [← ha]
    exact h3 i
  · rw [hgam]; linarith
  · rw [hgam]; linarith
