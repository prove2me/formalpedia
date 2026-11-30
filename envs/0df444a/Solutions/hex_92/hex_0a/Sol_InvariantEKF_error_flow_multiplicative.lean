-- Prove2me | solution 1 for InvariantEKF.error_flow_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:41:52.407496+00:00
-- url     : https://prove2.me/submissions/19b4c966-425c-4743-9a80-34deaeeaab85

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem _root_.solution {N : ℕ} {U : Type*} (G : Set (Matrix (Fin N) (Fin N) ℝ))
    (hG : IsMatrixLieGroup G) (g : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hg : ∀ v, ∀ a ∈ G, ∀ b ∈ G, g v (a * b) = a * g v b + g v a * b)
    (u : ℝ → U) (hreg : IsLocLipschitzField (fun t => g (u t)))
    (η η' ζ : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hη : IsSolution (fun t => g (u t)) (Set.Ici 0) η) (hηG : ∀ t, 0 ≤ t → η t ∈ G)
    (hη' : IsSolution (fun t => g (u t)) (Set.Ici 0) η') (hη'G : ∀ t, 0 ≤ t → η' t ∈ G)
    (hζ : IsSolution (fun t => g (u t)) (Set.Ici 0) ζ) (h0 : ζ 0 = η 0 * η' 0) :
    ∀ t, 0 ≤ t → ζ t = η t * η' t := by
  let P := fun t => η t * η' t
  have hp : IsSolution (fun t => g (u t)) (Set.Ici 0) P := by
    intro t ht i j
    dsimp only [P]
    rw [hg (u t) _ (hηG _ ht) _ (hη'G _ ht), add_comm]
    simp only [P, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact HasDerivWithinAt.fun_sum (fun k _ => (hη t ht i k).mul (hη' t ht k j))
  letI := Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  letI := Matrix.frobeniusNormedSpace (R := ℝ) (m := Fin N) (n := Fin N) (α := ℝ)
  have hn (X : Matrix (Fin N) (Fin N) ℝ) : ‖X‖ = frob X := by
    simp [Matrix.frobenius_norm_def, frob, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs]
  have hd {X} (hX : IsSolution (fun t => g (u t)) (Set.Ici 0) X) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt X (g (u t) (X t)) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hX t ht i)
  have hc {X} (hX : IsSolution (fun t => g (u t)) (Set.Ici 0) X) : ContinuousOn X (Set.Ici 0) :=
    fun t ht => (hd hX t ht).continuousWithinAt
  intro T hT
  let S : Set ℝ := {s | ζ (max 0 s) = P (max 0 s)}
  have hcl : IsClosed S := isClosed_eq
    ((hc hζ).comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
    ((hc hp).comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
  have hST : T ∈ S := by
    apply (hcl.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (by simpa [S, P] using h0) hT
    intro x hx
    have hx0 := hx.2.1
    have he : ζ x = P x := by simpa [S, max_eq_right hx0] using hx.1
    obtain ⟨r, hr, K, hK⟩ := hreg T (ζ x)
    let B := Metric.ball (ζ x) r
    have hnear : {s | ζ s ∈ B ∧ P s ∈ B} ∈ 𝓝[≥] x := by
      apply Filter.inter_mem
      · exact ((hc hζ x hx0).mono (Set.Ici_subset_Ici.mpr hx0)) (Metric.ball_mem_nhds _ hr)
      · exact ((hc hp x hx0).mono (Set.Ici_subset_Ici.mpr hx0)) (by rw [← he]; exact Metric.ball_mem_nhds _ hr)
    obtain ⟨b, hb, hB⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hnear
    let y := min b T
    have hy : x < y := lt_min hb hx.2.2
    have hs (s) (hs : s ∈ Set.Ico x y) := hB (show s ∈ Set.Icc x b from
      ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩)
    have hu : Set.EqOn ζ P (Set.Icc x y) := by
      apply ODE_solution_unique_of_mem_Icc_right (v := fun t => g (u t)) (s := fun _ => B)
        (K := Real.toNNReal K)
      · intro s ht
        apply lipschitzOnWith_iff_dist_le_mul.mpr
        intro X hX Y hY
        simp only [Metric.mem_ball, dist_eq_norm, hn, B] at hX hY ⊢
        exact (hK s ⟨hx0.trans ht.1, ht.2.le.trans (min_le_right _ _)⟩ X Y hX hY).trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.sqrt_nonneg _))
      · exact (hc hζ).mono fun s ht => hx0.trans ht.1
      · exact fun s ht => (hd hζ s (hx0.trans ht.1)).mono (Set.Ici_subset_Ici.mpr (hx0.trans ht.1))
      · exact fun s ht => (hs s ht).1
      · exact (hc hp).mono fun s ht => hx0.trans ht.1
      · exact fun s ht => (hd hp s (hx0.trans ht.1)).mono (Set.Ici_subset_Ici.mpr (hx0.trans ht.1))
      · exact fun s ht => (hs s ht).2
      · exact he
    exact ⟨y, by simpa [S, max_eq_right (hx0.trans hy.le)] using hu ⟨hy.le, le_rfl⟩,
      hy, min_le_right _ _⟩
  simpa [S, P, max_eq_right hT] using hST

end InvariantEKF
