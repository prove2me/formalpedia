-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.lifting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:56.455149+00:00
-- url     : https://prove2.me/submissions/b27cc27f-ac3b-4784-939f-e8e0ad9cd65b

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor

open Matrix

open WeightedSpectralSketch.LowerBound

theorem solution {V : Type*} [Fintype V] [DecidableEq V] {N K : ℕ}
    (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V)
    (B : Matrix (Fin K) (EdgeSlot {v // v ∉ C}) ℝ) (T : Matrix (Fin N) (Fin K) ℝ)
    (c : EdgeSlot {v // v ∉ C} → anchorEdges C → ℝ)
    (h1 : ∀ e, AnchorGood A C (liftEdge C e).1 →
      Aᵀ (liftEdge C e) = T *ᵥ Bᵀ e + anchorMat A C *ᵥ c e ∧ ∑ k, c e k ^ 2 ≤ 3)
    (h2 : ∀ e, ¬ AnchorGood A C (liftEdge C e).1 → Bᵀ e = 0 ∧ c e = 0)
    (q : EdgeSlot {v // v ∉ C}) (hq : AnchorGood A C (liftEdge C q).1)
    (f : {e : EdgeSlot {v // v ∉ C} // e ≠ q} → ℝ) (hrep : Bᵀ q = ∑ e, f e • Bᵀ e.1)
    (hf : ∀ e, Bᵀ e.1 = 0 → f e = 0) :
    ∃ c' : anchorEdges C → ℝ,
      Aᵀ (liftEdge C q) = ∑ e, f e • Aᵀ (liftEdge C e.1) + anchorMat A C *ᵥ c' ∧
      ∑ k, c' k ^ 2 ≤ 6 * (1 + (Fintype.card {v // v ∉ C} : ℝ) ^ 2 * ∑ e, f e ^ 2) := by
  classical
  set M := anchorMat A C
  refine ⟨c q - ∑ e, f e • c e.1, ?_, ?_⟩
  · have hterm : ∀ e : {e : EdgeSlot {v // v ∉ C} // e ≠ q},
        f e • Aᵀ (liftEdge C e.1) = f e • (T *ᵥ Bᵀ e.1 + M *ᵥ c e.1) := by
      intro e
      by_cases hg : AnchorGood A C (liftEdge C e.1).1
      · rw [(h1 e.1 hg).1]
      · rw [hf e (h2 e.1 hg).1]; simp
    have hsum : ∑ e, f e • Aᵀ (liftEdge C e.1) =
        T *ᵥ Bᵀ q + M *ᵥ (∑ e, f e • c e.1) := by
      rw [Finset.sum_congr rfl (fun e _ => hterm e), hrep]
      simp only [smul_add, Finset.sum_add_distrib, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hsum, (h1 q hq).1, Matrix.mulVec_sub]
    abel
  · -- norm bound
    set E := EuclideanSpace ℝ (anchorEdges C)
    have hn : ∀ x : anchorEdges C → ℝ, ‖(WithLp.toLp 2 x : E)‖ ^ 2 = ∑ k, x k ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hce : ∀ e, ‖(WithLp.toLp 2 (c e) : E)‖ ≤ Real.sqrt 3 := by
      intro e
      by_cases hg : AnchorGood A C (liftEdge C e).1
      · rw [← Real.sqrt_sq (norm_nonneg _), hn]
        exact Real.sqrt_le_sqrt (h1 e hg).2
      · rw [(h2 e hg).2]; simp
    have hvec : (WithLp.toLp 2 (c q - ∑ e, f e • c e.1) : E) =
        (WithLp.toLp 2 (c q) : E) - ∑ e, f e • (WithLp.toLp 2 (c e.1) : E) := by
      ext k
      simp [Finset.sum_apply]
    set S := ∑ e, |f e|
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun e _ => abs_nonneg _)
    have hnorm : ‖(WithLp.toLp 2 (c q - ∑ e, f e • c e.1) : E)‖ ≤ Real.sqrt 3 * (1 + S) := by
      rw [hvec]
      calc _ ≤ ‖(WithLp.toLp 2 (c q) : E)‖ + ‖∑ e, f e • (WithLp.toLp 2 (c e.1) : E)‖ :=
            norm_sub_le _ _
        _ ≤ ‖(WithLp.toLp 2 (c q) : E)‖ + ∑ e, ‖f e • (WithLp.toLp 2 (c e.1) : E)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ Real.sqrt 3 + ∑ e, |f e| * Real.sqrt 3 := by
            gcongr with e
            · exact hce q
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hce e.1) (abs_nonneg _)
        _ = Real.sqrt 3 * (1 + S) := by rw [← Finset.sum_mul]; ring
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : ∑ k, (c q - ∑ e, f e • c e.1) k ^ 2 ≤ 3 * (1 + S) ^ 2 := by
      rw [← hn]
      calc _ ≤ (Real.sqrt 3 * (1 + S)) ^ 2 := by
            gcongr
        _ = 3 * (1 + S) ^ 2 := by rw [mul_pow, h3]
    -- S^2 ≤ card * Σ f^2
    have hcs : S ^ 2 ≤ (Fintype.card {e : EdgeSlot {v // v ∉ C} // e ≠ q} : ℝ) * ∑ e, f e ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset {e : EdgeSlot {v // v ∉ C} // e ≠ q}))
        (f := fun e => |f e|)
      simpa [sq_abs, Finset.card_univ] using this
    have hcard : (Fintype.card {e : EdgeSlot {v // v ∉ C} // e ≠ q} : ℝ) ≤
        (Fintype.card {v // v ∉ C} : ℝ) ^ 2 := by
      have h1' : Fintype.card {e : EdgeSlot {v // v ∉ C} // e ≠ q} ≤
          Fintype.card (EdgeSlot {v // v ∉ C}) := Fintype.card_subtype_le _
      have h2' : Fintype.card (EdgeSlot {v // v ∉ C}) ≤ Fintype.card (Sym2 {v // v ∉ C}) :=
        Fintype.card_subtype_le _
      have h3' : Fintype.card (Sym2 {v // v ∉ C}) ≤ Fintype.card ({v // v ∉ C} × {v // v ∉ C}) :=
        Fintype.card_le_of_surjective _ Sym2.mk_surjective
      rw [Fintype.card_prod] at h3'
      have : Fintype.card {e : EdgeSlot {v // v ∉ C} // e ≠ q} ≤ Fintype.card {v // v ∉ C} ^ 2 := by
        rw [sq]; omega
      exact_mod_cast this
    have hf2 : 0 ≤ ∑ e, f e ^ 2 := Finset.sum_nonneg (fun e _ => sq_nonneg _)
    have : S ^ 2 ≤ (Fintype.card {v // v ∉ C} : ℝ) ^ 2 * ∑ e, f e ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard hf2)
    nlinarith [sq_nonneg (S - 1)]
