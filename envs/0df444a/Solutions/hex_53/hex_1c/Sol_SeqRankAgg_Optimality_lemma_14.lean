-- Prove2me | solution 1 for SeqRankAgg.Optimality.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:41:05.878242+00:00
-- url     : https://prove2.me/submissions/d0f5c413-c56b-43a5-bc29-c21996bf5589

import Mathlib
import Definitions.hex_cc.hex_fc.Def_SeqRankAgg_Optimality_Model

open MeasureTheory Filter
open scoped ENNReal
open SeqRankAgg.Optimality

lemma l14_sameRank_alt {m : ℕ} {θ θ' y : Fin m → ℝ} (hs : SameRank θ θ')
    (hy : ¬ SameRank y θ') : ¬ SameRank y θ := by
  intro h; exact hy (fun i j => (h i j).trans (hs i j))

/-- Lower bound for the weighted sum, and the Lipschitz estimate, combined into an
estimate on `innerMin`. -/
lemma l14_innerMin_le {m : ℕ} (M : CompModel m) (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (θ θ' : Fin m → ℝ) (hs : SameRank θ θ') (wgt : Fin (numPairs m) → ℝ)
    (B d : ℝ)
    (hbdd : ∀ y : Fin m → ℝ, y ∈ W ρ → B ≤ ∑ a, wgt a * Dij M (pairOf m a) θ y)
    (hlip : ∀ y : Fin m → ℝ, y ∈ W ρ →
      ∑ a, wgt a * Dij M (pairOf m a) θ y ≤ ∑ a, wgt a * Dij M (pairOf m a) θ' y + d)
    (hd : 0 ≤ d) :
    innerMin M ρ θ wgt ≤ innerMin M ρ θ' wgt + d := by
  unfold innerMin
  rcases isEmpty_or_nonempty (Alt ρ θ') with h | h
  · rw [Real.iInf_of_isEmpty (f := fun θ'' : Alt ρ θ' => _)]
    rcases isEmpty_or_nonempty (Alt ρ θ) with h2 | ⟨⟨y, hyW, hy⟩⟩
    · rw [Real.iInf_of_isEmpty (f := fun θ'' : Alt ρ θ => _)]; linarith
    · exfalso
      have hs' : SameRank θ' θ := fun i j => (hs i j).symm
      exact h.false ⟨y, hyW, l14_sameRank_alt hs' hy⟩
  · have hB : BddBelow (Set.range fun θ'' : Alt ρ θ =>
        ∑ a, wgt a * Dij M (pairOf m a) θ θ''.1) :=
      ⟨B, by rintro _ ⟨y, rfl⟩; exact hbdd y.1 y.2.1⟩
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro y
    rw [sub_le_iff_le_add]
    exact (ciInf_le hB ⟨y.1, y.2.1, l14_sameRank_alt hs y.2.2⟩).trans (hlip y.1 y.2.1)

lemma l14_exp_lip {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have key : ∀ u v : ℝ, u ≤ 0 → v ≤ u → Real.exp u - Real.exp v ≤ u - v := by
    intro u v hu hvu
    have h1 : Real.exp v = Real.exp u * Real.exp (v - u) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : v - u + 1 ≤ Real.exp (v - u) := Real.add_one_le_exp _
    have h3 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have h4 : 0 < Real.exp u := Real.exp_pos u
    rw [h1]
    nlinarith
  rcases le_total v u with h | h
  · have := key u v hu h
    have : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := key v u hv h
    have : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem solution {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ) :
    ∃ κD : ℝ, 0 < κD ∧ ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ,
      SameRank θ θ' → |Dfun M ρ θ' - Dfun M ρ θ| ≤ κD * ‖θ' - θ‖ := by
  obtain ⟨R, hR⟩ := hA1.1.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set G : (Fin m → ℝ) → (Pair m × Bool → ℝ) := fun θ q => Real.log (M.f q.1 θ q.2) with hGdef
  have hGc : ContDiff ℝ 1 G := contDiff_pi.2 fun q => hA3.1 q.1 q.2
  obtain ⟨L, hL⟩ := hGc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Fin m → ℝ) R) (isCompact_closedBall (0 : Fin m → ℝ) R)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Fin m → ℝ) R).exists_bound_of_continuousOn
    hGc.continuous.continuousOn
  set C := max C0 0 with hCdef
  have hC0le : 0 ≤ C := le_max_right _ _
  have hGb : ∀ θ ∈ W ρ, ∀ a x, |Real.log (M.f a θ x)| ≤ C := by
    intro θ hθ a x
    have h1 := norm_le_pi_norm (G θ) (a, x)
    have h2 := hC0 θ (hR hθ)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (h2.trans (le_max_left _ _))
  have hGl : ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, ∀ a x,
      |Real.log (M.f a θ x) - Real.log (M.f a θ' x)| ≤ L * ‖θ - θ'‖ := by
    intro θ hθ θ' hθ' a x
    have h1 := norm_le_pi_norm (G θ - G θ') (a, x)
    have h2 := hL.dist_le_mul θ (hR hθ) θ' (hR hθ')
    rw [dist_eq_norm, dist_eq_norm] at h2
    rw [Real.norm_eq_abs] at h1
    exact h1.trans h2
  have hf1 : ∀ a θ x, M.f a θ x ≤ 1 := by
    intro a θ x
    have := M.sum_one a θ
    have h0 := M.pos a θ (!x)
    cases x <;> simp at h0 <;> linarith
  have hlogf : ∀ a θ x, Real.log (M.f a θ x) ≤ 0 := fun a θ x =>
    Real.log_nonpos (M.pos a θ x).le (hf1 a θ x)
  have hDij : ∀ a θ y, Dij M a θ y =
      ∑ x : Bool, M.f a θ x * (Real.log (M.f a θ x) - Real.log (M.f a y x)) := by
    intro a θ y
    unfold Dij
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.log_div (M.pos a θ x).ne' (M.pos a y x).ne']
  set κ0 : ℝ := 2 * ((2 * C + 1) * L) with hκ0
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hκ0nn : 0 ≤ κ0 := by positivity
  -- per-term estimates
  have hterm_bd : ∀ a, ∀ θ ∈ W ρ, ∀ y ∈ W ρ, ∀ x : Bool,
      |M.f a θ x * (Real.log (M.f a θ x) - Real.log (M.f a y x))| ≤ 2 * C := by
    intro a θ hθ y hy x
    rw [abs_mul, abs_of_pos (M.pos a θ x)]
    have h1 := hGb θ hθ a x
    have h2 := hGb y hy a x
    have h3 : |Real.log (M.f a θ x) - Real.log (M.f a y x)| ≤ 2 * C := by
      have := abs_sub (Real.log (M.f a θ x)) (Real.log (M.f a y x)); linarith
    calc M.f a θ x * |Real.log (M.f a θ x) - Real.log (M.f a y x)| ≤ 1 * (2 * C) :=
          mul_le_mul (hf1 a θ x) h3 (abs_nonneg _) zero_le_one
      _ = 2 * C := one_mul _
  have hterm_lip : ∀ a, ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, ∀ y ∈ W ρ, ∀ x : Bool,
      M.f a θ x * (Real.log (M.f a θ x) - Real.log (M.f a y x)) ≤
        M.f a θ' x * (Real.log (M.f a θ' x) - Real.log (M.f a y x)) +
          (2 * C + 1) * L * ‖θ - θ'‖ := by
    intro a θ hθ θ' hθ' y hy x
    set g := Real.log (M.f a θ x)
    set g' := Real.log (M.f a θ' x)
    set gy := Real.log (M.f a y x)
    have hf : M.f a θ x = Real.exp g := (Real.exp_log (M.pos a θ x)).symm
    have hf' : M.f a θ' x = Real.exp g' := (Real.exp_log (M.pos a θ' x)).symm
    have e : M.f a θ x * (g - gy) - M.f a θ' x * (g' - gy) =
        (M.f a θ x - M.f a θ' x) * (g - gy) + M.f a θ' x * (g - g') := by ring
    have hgg : |g - g'| ≤ L * ‖θ - θ'‖ := hGl θ hθ θ' hθ' a x
    have hff : |M.f a θ x - M.f a θ' x| ≤ L * ‖θ - θ'‖ := by
      rw [hf, hf']; exact (l14_exp_lip (hlogf a θ x) (hlogf a θ' x)).trans hgg
    have hgy : |g - gy| ≤ 2 * C := by
      have := abs_sub g gy
      have := hGb θ hθ a x
      have := hGb y hy a x
      linarith
    have t1 : |(M.f a θ x - M.f a θ' x) * (g - gy)| ≤ L * ‖θ - θ'‖ * (2 * C) := by
      rw [abs_mul]; exact mul_le_mul hff hgy (abs_nonneg _) (by positivity)
    have t2 : |M.f a θ' x * (g - g')| ≤ L * ‖θ - θ'‖ := by
      rw [abs_mul, abs_of_pos (M.pos a θ' x)]
      calc M.f a θ' x * |g - g'| ≤ 1 * (L * ‖θ - θ'‖) :=
            mul_le_mul (hf1 a θ' x) hgg (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have := abs_add_le ((M.f a θ x - M.f a θ' x) * (g - gy)) (M.f a θ' x * (g - g'))
    have := le_abs_self (M.f a θ x * (g - gy) - M.f a θ' x * (g' - gy))
    rw [e] at this
    nlinarith
  have hD_bd : ∀ a, ∀ θ ∈ W ρ, ∀ y ∈ W ρ, |Dij M a θ y| ≤ 4 * C := by
    intro a θ hθ y hy
    rw [hDij, Fintype.sum_bool]
    have := hterm_bd a θ hθ y hy true
    have := hterm_bd a θ hθ y hy false
    have := abs_add_le (M.f a θ true * (Real.log (M.f a θ true) - Real.log (M.f a y true)))
      (M.f a θ false * (Real.log (M.f a θ false) - Real.log (M.f a y false)))
    linarith
  have hD_lip : ∀ a, ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, ∀ y ∈ W ρ,
      Dij M a θ y ≤ Dij M a θ' y + κ0 * ‖θ - θ'‖ := by
    intro a θ hθ θ' hθ' y hy
    rw [hDij, hDij, Fintype.sum_bool, Fintype.sum_bool]
    have := hterm_lip a θ hθ θ' hθ' y hy true
    have := hterm_lip a θ hθ θ' hθ' y hy false
    rw [hκ0]; linarith
  -- weighted sums
  have hW_bd : ∀ wgt ∈ simplex (numPairs m), ∀ θ ∈ W ρ, ∀ y ∈ W ρ,
      |∑ a, wgt a * Dij M (pairOf m a) θ y| ≤ 4 * C := by
    intro wgt hw θ hθ y hy
    calc |∑ a, wgt a * Dij M (pairOf m a) θ y| ≤ ∑ a, |wgt a * Dij M (pairOf m a) θ y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, wgt a * (4 * C) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hw.1 a)]
          exact mul_le_mul_of_nonneg_left (hD_bd _ θ hθ y hy) (hw.1 a)
      _ = 4 * C := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hW_lip : ∀ wgt ∈ simplex (numPairs m), ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, ∀ y ∈ W ρ,
      ∑ a, wgt a * Dij M (pairOf m a) θ y ≤
        ∑ a, wgt a * Dij M (pairOf m a) θ' y + κ0 * ‖θ - θ'‖ := by
    intro wgt hw θ hθ θ' hθ' y hy
    calc ∑ a, wgt a * Dij M (pairOf m a) θ y
        ≤ ∑ a, wgt a * (Dij M (pairOf m a) θ' y + κ0 * ‖θ - θ'‖) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hD_lip _ θ hθ θ' hθ' y hy) (hw.1 a)
      _ = ∑ a, wgt a * Dij M (pairOf m a) θ' y + κ0 * ‖θ - θ'‖ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]
  have hIM_le : ∀ wgt ∈ simplex (numPairs m), ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, SameRank θ θ' →
      innerMin M ρ θ wgt ≤ innerMin M ρ θ' wgt + κ0 * ‖θ - θ'‖ := by
    intro wgt hw θ hθ θ' hθ' hs
    exact l14_innerMin_le M ρ θ θ' hs wgt (-(4 * C)) _
      (fun y hy => (neg_le_of_abs_le (hW_bd wgt hw θ hθ y hy)))
      (fun y hy => hW_lip wgt hw θ hθ θ' hθ' y hy) (by positivity)
  have hIM_ub : ∀ wgt ∈ simplex (numPairs m), ∀ θ ∈ W ρ, innerMin M ρ θ wgt ≤ 4 * C := by
    intro wgt hw θ hθ
    unfold innerMin
    rcases isEmpty_or_nonempty (Alt ρ θ) with h | h
    · rw [Real.iInf_of_isEmpty (f := fun θ'' : Alt ρ θ => _)]; linarith
    · obtain ⟨y⟩ := h
      have hB : BddBelow (Set.range fun θ'' : Alt ρ θ =>
          ∑ a, wgt a * Dij M (pairOf m a) θ θ''.1) :=
        ⟨-(4 * C), by rintro _ ⟨z, rfl⟩; exact neg_le_of_abs_le (hW_bd wgt hw θ hθ z.1 z.2.1)⟩
      exact (ciInf_le hB y).trans (le_of_abs_le (hW_bd wgt hw θ hθ y.1 y.2.1))
  have hNpos : 0 < numPairs m := by
    unfold numPairs
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  have hsimp_ne : Nonempty (simplex (numPairs m)) := by
    refine ⟨⟨Pi.single ⟨0, hNpos⟩ 1, fun a => ?_, ?_⟩⟩
    · by_cases h : a = ⟨0, hNpos⟩
      · subst h; simp
      · simp [h]
    · simp
  have hDf_le : ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ, SameRank θ θ' →
      Dfun M ρ θ ≤ Dfun M ρ θ' + κ0 * ‖θ - θ'‖ := by
    intro θ hθ θ' hθ' hs
    unfold Dfun
    have hB : BddAbove (Set.range fun w : simplex (numPairs m) => innerMin M ρ θ' w.1) :=
      ⟨4 * C, by rintro _ ⟨w, rfl⟩; exact hIM_ub w.1 w.2 θ' hθ'⟩
    apply ciSup_le
    intro w
    exact (hIM_le w.1 w.2 θ hθ θ' hθ' hs).trans
      (by linarith [le_ciSup hB w])
  refine ⟨κ0 + 1, by linarith, fun θ hθ θ' hθ' hs => ?_⟩
  have hs' : SameRank θ' θ := fun i j => (hs i j).symm
  have h1 := hDf_le θ hθ θ' hθ' hs
  have h2 := hDf_le θ' hθ' θ hθ hs'
  rw [norm_sub_rev θ θ'] at h1
  have : κ0 * ‖θ' - θ‖ ≤ (κ0 + 1) * ‖θ' - θ‖ := by nlinarith [norm_nonneg (θ' - θ)]
  rw [abs_le]; constructor <;> linarith
