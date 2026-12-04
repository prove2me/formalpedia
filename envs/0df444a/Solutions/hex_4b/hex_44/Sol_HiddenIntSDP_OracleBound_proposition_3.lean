-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:12:34.768822+00:00
-- url     : https://prove2.me/submissions/6e0bda1a-4a92-4303-a9cd-5fa119e135d8

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound

namespace HiddenIntSDPAux

theorem quad_diff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) ⬝ᵥ
      (M.mulVec (Pi.single i 1 - Pi.single j 1)) = M i i - M i j - M j i + M j j := by
  simp [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct]
  ring


theorem fact2 {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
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

theorem grp {n k : ℕ} (sig : Fin n → Fin k) (B : Matrix (Fin n) (Fin n) ℝ)
    (F : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, F (sig i) (sig j) * B i j =
      ∑ a, ∑ b, F a b * ∑ i ∈ Finset.univ.filter (fun i => sig i = a),
        ∑ j ∈ Finset.univ.filter (fun j => sig j = b), B i j := by
  classical
  have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := sig)
    (fun _ _ => Finset.mem_univ _) (fun i => ∑ j, F (sig i) (sig j) * B i j)
  rw [← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := sig)
    (fun _ _ => Finset.mem_univ _) (fun j => F (sig i) (sig j) * B i j)
  rw [← h2]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

end HiddenIntSDPAux

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (hbal : Balanced n k sig) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : SDPFeasible n k Y) :
    S4 mu sig Y = -(1 / 2 : ℝ) * (∑ a, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
        ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a),
          ∑ j ∈ Finset.univ.filter (fun j => sig j = b), (Y - Ystar sig) i j)) ∧
      S4 mu sig Y ≤ -(1 / 4 : ℝ) * minSep mu ^ 2 * gamma sig Y := by
  classical
  open HiddenIntSDPAux in
  have f2 := fact2 hn hk sig hbal Y hY
  dsimp only at f2
  obtain ⟨-, hsign, hrowsplit, -, -, hg2, -⟩ := f2
  have hsym : ∀ i j, (Y - Ystar sig) i j = (Y - Ystar sig) j i := by
    intro i j
    have h1 : Y i j = Y j i := by
      have := hY.2.2.1.isHermitian.apply j i
      simpa using this
    show Y i j - (if sig i = sig j then (1 : ℝ) else 0) =
      Y j i - (if sig j = sig i then (1 : ℝ) else 0)
    rw [h1]
    congr 1
    by_cases h : sig i = sig j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  have hrow : ∀ i, ∑ j, (Y - Ystar sig) i j = 0 := by
    intro i
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => sig j = sig i)
      (fun j => (Y - Ystar sig) i j)
    have h3 := hrowsplit i
    rw [← this]
    linarith
  have hE : ∀ i j, (EH mu sig * (EH mu sig).transpose) i j =
      inner ℝ (mu (sig i)) (mu (sig j)) := by
    intro i j
    simp [Matrix.mul_apply, EH, PiLp.inner_apply, mul_comm]
  have hT : ∀ a b, a ≠ b → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => sig i = a),
      ∑ j ∈ Finset.univ.filter (fun j => sig j = b), (Y - Ystar sig) i j := by
    intro a b hab
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    exact ((hsign i j).2 (by rw [h1, h2]; exact hab)).1
  have hS4 : S4 mu sig Y =
      ∑ i, ∑ j, (Y - Ystar sig) i j * inner ℝ (mu (sig i)) (mu (sig j)) := by
    unfold S4 frob
    simp only [hE]
  rw [hS4]
  generalize Y - Ystar sig = M at hsym hrow hT hg2 ⊢
  have part1 : ∑ i, ∑ j, M i j * inner ℝ (mu (sig i)) (mu (sig j)) =
      -(1 / 2 : ℝ) * (∑ a, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
        ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j)) := by
    have hin : ∀ i j, M i j * inner ℝ (mu (sig i)) (mu (sig j)) =
        (1 / 2) * (‖mu (sig i)‖ ^ 2 * M i j) + (1 / 2) * (‖mu (sig j)‖ ^ 2 * M i j) -
          (1 / 2) * (‖mu (sig i) - mu (sig j)‖ ^ 2 * M i j) := by
      intro i j
      rw [norm_sub_sq_real]
      ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hin i j))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have z1 : ∑ i, ∑ j, (1 / 2 : ℝ) * (‖mu (sig i)‖ ^ 2 * M i j) = 0 := by
      simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
    have z2 : ∑ i, ∑ j, (1 / 2 : ℝ) * (‖mu (sig j)‖ ^ 2 * M i j) = 0 := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, (1 / 2 : ℝ) * (‖mu (sig j)‖ ^ 2 * M i j) =
          1 / 2 * (‖mu (sig j)‖ ^ 2 * ∑ i, M j i) := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]
      simp only [this, hrow, mul_zero, Finset.sum_const_zero]
    rw [z1, z2, zero_add, zero_sub]
    have hg : ∑ i, ∑ j, ‖mu (sig i) - mu (sig j)‖ ^ 2 * M i j =
        ∑ a, ∑ b, ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) :=
      HiddenIntSDPAux.grp sig M (fun a b => ‖mu a - mu b‖ ^ 2)
    have hdiag : ∀ a, ∑ b, ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) =
        ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) := by
      intro a
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b = a
      · rw [if_neg (not_not.mpr h), h, sub_self, norm_zero]
        simp
      · rw [if_pos h]
    simp only [← Finset.mul_sum]
    rw [hg]
    simp only [hdiag]
    ring
  refine ⟨part1, ?_⟩
  have hms0 : 0 ≤ minSep mu := Real.iInf_nonneg (fun p => norm_nonneg _)
  have hms : ∀ a b, a ≠ b → minSep mu ≤ ‖mu a - mu b‖ := fun a b hab =>
    ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
      (⟨(a, b), hab⟩ : {p : Fin k × Fin k // p.1 ≠ p.2})
  have hγ : gamma sig Y / 2 = ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) := by
    rw [hg2]
    have hgr := HiddenIntSDPAux.grp sig M (fun a b => if a ≠ b then (1 : ℝ) else 0)
    have l : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => sig i ≠ sig j), M i j =
        ∑ j, (if sig i ≠ sig j then (1 : ℝ) else 0) * M i j := by
      intro i
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have r : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) =
        ∑ b, (if a ≠ b then (1 : ℝ) else 0) * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) := by
      intro a
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b = a
      · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]
        simp
      · rw [if_pos h, if_pos (fun e => h e.symm)]
        simp
    simp only [l, r]
    exact hgr
  rw [part1]
  have key : minSep mu ^ 2 * (gamma sig Y / 2) ≤
      ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), ‖mu a - mu b‖ ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => sig i = a), ∑ j ∈ Finset.univ.filter (fun j => sig j = b), M i j) := by
    rw [hγ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hab : a ≠ b := fun e => (Finset.mem_filter.mp hb).2 e.symm
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hms0 (hms a b hab) 2) (hT a b hab)
  linarith [key]
