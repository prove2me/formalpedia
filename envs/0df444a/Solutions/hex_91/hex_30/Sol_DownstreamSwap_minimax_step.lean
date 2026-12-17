-- Prove2me | solution 1 for DownstreamSwap.minimax_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:25:36.603701+00:00
-- url     : https://prove2.me/submissions/f09dfa4e-3c08-4200-ba98-a762209c4da6

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
open DownstreamSwap Finset

theorem solution {d : ℕ} {C : Set (Fin d → ℝ)} (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hC : C.Nonempty) (P : Finset (Fin d → ℝ)) {ε : ℝ} (hn : IsLinftyNet C P ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : J → P → Fin d) (s : J → P → Bool) :
    ∃ p ∈ stdSimplex ℝ P, ∀ y ∈ C,
      (∑ x : P, p x * ∑ j, w j * ((if s j x then (1:ℝ) else -1) *
        (y (i j x) - x.val (i j x)))) ≤ ε * ∑ j, w j := by
  classical
  let l (x : P) (y : Fin d → ℝ) :=
    ∑ j, w j * ((if s j x then (1:ℝ) else -1) * (y (i j x) - x.val (i j x)))
  let g (p : P → ℝ) (y : Fin d → ℝ) := ∑ x, p x * l x y
  obtain ⟨z,hz⟩ := hC
  obtain ⟨x,hx,-⟩ := hn.2 z hz
  have hne : (stdSimplex ℝ P).Nonempty := ⟨_,single_mem_stdSimplex ℝ (⟨x,hx⟩ : P)⟩
  have left (y : Fin d → ℝ) : ConvexOn ℝ (stdSimplex ℝ P) (fun p => g p y) := by
    refine ⟨convex_stdSimplex _ _,?_⟩
    intro p _ q _ a b _ _ _
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, mul_sum]
    exact le_rfl
  have right (p : P → ℝ) : ConcaveOn ℝ C (g p) := by
    refine ⟨hc,?_⟩
    intro y _ z _ a b ha hb hab
    simp only [g, l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro j _
    linear_combination -(p x * w j * (if s j x then (1:ℝ) else -1) * x.val (i j x)) * hab
  obtain ⟨p,hp,y,hy,hs⟩ := Sion.exists_isSaddlePointOn (f := g)
    hne (convex_stdSimplex _ _) (isCompact_stdSimplex ℝ P)
    (fun y _ => (show Continuous (fun p => g p y) by unfold g; fun_prop).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => (left y).quasiconvexOn) hc ⟨z,hz⟩ hcomp
    (fun p _ => (show Continuous (g p) by unfold g l; fun_prop).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => (right p).quasiconcaveOn)
  obtain ⟨z,hz,hnear⟩ := hn.2 y hy
  let a : P := ⟨z,hz⟩
  refine ⟨p,hp, fun y' hy' => (hs _ (single_mem_stdSimplex ℝ a) y' hy').trans ?_⟩
  simp only [g, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, l]
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have h := (norm_le_pi_norm (y-z) (i j a)).trans hnear
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  split
  · simpa using (le_abs_self _).trans h
  · simpa using (neg_le_abs _).trans h
