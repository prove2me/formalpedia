-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.orbit_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:46.248512+00:00
-- url     : https://prove2.me/submissions/e9592fa9-9505-4890-bfcd-bd129690df49

import Definitions.hex_71.hex_d7.Def_InvariantMoneySecurity_Decomposition_FiniteScheme
set_option autoImplicit false

namespace InvariantMoneySecurity.Decomposition
namespace LA4

variable {n : ℕ} (D : FiniteScheme n)

theorem LA4_inv_symm (j : Fin D.moveCount) :
    (D.move (D.inverseIndex j)).symm = D.move j := by
  rw [D.inverse_eq]; rfl

theorem LA4_reaches_symm {a b : D.Object} (h : D.Reaches a b) : D.Reaches b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨j, hj⟩ := hst
    refine Relation.ReflTransGen.head ⟨D.inverseIndex j, ?_⟩ ih
    rw [D.inverse_eq, ← hj]; simp

theorem LA4_reaches_symm_move {x y : D.Object} (j : Fin D.moveCount) (h : D.Reaches x y) :
    D.Reaches x ((D.move j).symm y) := by
  refine Relation.ReflTransGen.tail h ⟨D.inverseIndex j, ?_⟩
  rw [D.inverse_eq]

theorem LA4_mem_orbit (x y : D.Object) : y.val ∈ D.orbit x ↔ D.Reaches x y := by
  unfold FiniteScheme.orbit
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h, hr⟩; exact hr
  · intro hr; exact ⟨y.2, y.2, hr⟩

theorem LA4_orbit_sub (x : D.Object) {y : Bits n} (hy : y ∈ D.orbit x) : y ∈ D.ground := by
  unfold FiniteScheme.orbit at hy
  simp only [Finset.mem_filter] at hy
  exact hy.1

theorem LA4_move_mulVec (j : Fin D.moveCount) (v : Bits n → ℂ) (y : Bits n) :
    (D.moveOperator j).mulVec v y =
      if h : y ∈ D.ground then v ((D.move j).symm ⟨y, h⟩).val else 0 := by
  simp only [Matrix.mulVec, dotProduct, FiniteScheme.moveOperator]
  split_ifs with hy
  · rw [Finset.sum_eq_single ((D.move j).symm ⟨y, hy⟩).val]
    · rw [dif_pos ((D.move j).symm ⟨y, hy⟩).2]
      simp
    · intro z _ hz
      split_ifs with hz2 hz3
      · exfalso; apply hz
        have : D.move j ⟨z, hz2⟩ = ⟨y, hy⟩ := Subtype.ext hz3
        rw [← this]; simp
      · simp
      · simp
    · simp
  · apply Finset.sum_eq_zero
    intro z _
    split_ifs with hz2 hz3
    · exfalso; apply hy; rw [← hz3]; exact (D.move j ⟨z, hz2⟩).2
    · simp
    · simp

theorem LA4_ground_mulVec (v : Bits n → ℂ) (y : Bits n) :
    D.groundProjector.mulVec v y = if y ∈ D.ground then v y else 0 := by
  simp only [FiniteScheme.groundProjector, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem LA4_walk_mulVec (v : Bits n → ℂ) (y : Bits n) :
    D.walk.mulVec v y = (1 / 2 : ℂ) * ((if y ∈ D.ground then v y else 0) +
      (D.moveCount : ℂ)⁻¹ * ∑ j, (if h : y ∈ D.ground then
        v ((D.move j).symm ⟨y, h⟩).val else 0)) := by
  unfold FiniteScheme.walk
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    LA4_ground_mulVec, LA4_move_mulVec]

/-- Maximum principle: a real function satisfying the averaging identity on the orbit of `x`
is constant there. -/
theorem LA4_const (x : D.Object) (f : D.Object → ℝ)
    (hf : ∀ y, D.Reaches x y → (D.moveCount : ℝ) * f y = ∑ j, f ((D.move j).symm y)) :
    ∀ y, D.Reaches x y → f y = f x := by
  classical
  set T : Finset D.Object := Finset.univ.filter fun y => D.Reaches x y with hT
  have hxT : x ∈ T := by
    rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  obtain ⟨y0, hy0T, hmax⟩ := Finset.exists_max_image T f ⟨x, hxT⟩
  have hy0 : D.Reaches x y0 := by simpa [hT] using hy0T
  have hle : ∀ y, D.Reaches x y → f y ≤ f y0 := fun y hy => hmax y (by simp [hT, hy])
  have key : ∀ y, D.Reaches y0 y → f y = f y0 := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail hab hst ih =>
      rename_i a b
      obtain ⟨j, hj⟩ := hst
      have hxa : D.Reaches x a := hy0.trans hab
      have hsum : ∑ k, (f y0 - f ((D.move k).symm a)) = 0 := by
        rw [Finset.sum_sub_distrib, ← hf a hxa, ih]
        simp
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin D.moveCount)),
          0 ≤ f y0 - f ((D.move k).symm a) := by
        intro k _
        have := hle _ (LA4_reaches_symm_move D k hxa)
        linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum (D.inverseIndex j)
        (Finset.mem_univ _)
      rw [LA4_inv_symm, hj] at h0
      linarith
  intro y hy
  rw [key y ((LA4_reaches_symm D hy0).trans hy), key x (LA4_reaches_symm D hy0)]

end LA4
end InvariantMoneySecurity.Decomposition

open InvariantMoneySecurity.Decomposition InvariantMoneySecurity.Decomposition.LA4 in
theorem solution {n : ℕ} (D : FiniteScheme n) (x : D.Object) :
    D.walk.mulVec (D.orbitVector x) = D.orbitVector x ∧
    ∀ v : Bits n → ℂ,
      (∀ y, y ∉ D.orbit x → v y = 0) → D.walk.mulVec v = v →
      ∃ c : ℂ, v = c • D.orbitVector x := by
  have hm : (D.moveCount : ℂ) ≠ 0 := by
    have := D.moves_nonempty; exact_mod_cast this.ne'
  constructor
  · funext y
    rw [LA4_walk_mulVec]
    by_cases hy : y ∈ D.ground
    · rw [if_pos hy]
      have hinv : ∀ j, D.orbitVector x ((D.move j).symm ⟨y, hy⟩).val = D.orbitVector x y := by
        intro j
        simp only [FiniteScheme.orbitVector, uniformVector]
        have e1 := LA4_mem_orbit D x ((D.move j).symm ⟨y, hy⟩)
        have e2 := LA4_mem_orbit D x ⟨y, hy⟩
        have : (((D.move j).symm ⟨y, hy⟩).val ∈ D.orbit x) ↔ (y ∈ D.orbit x) := by
          rw [e1]; simp only at e2; rw [e2]
          constructor
          · intro h
            exact Relation.ReflTransGen.tail h
              (⟨j, by simp⟩ : ∃ k, D.move k ((D.move j).symm ⟨y, hy⟩) = ⟨y, hy⟩)
          · exact LA4_reaches_symm_move D j
        by_cases h : y ∈ D.orbit x
        · rw [if_pos (this.2 h), if_pos h]
        · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
      simp only [dif_pos hy, hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    · rw [if_neg hy]
      simp only [dif_neg hy, Finset.sum_const_zero, mul_zero, add_zero]
      have : D.orbitVector x y = 0 := by
        simp only [FiniteScheme.orbitVector, uniformVector]
        rw [if_neg (fun h => hy (LA4_orbit_sub D x h))]
      rw [this]; try ring
  · intro v hsupp hfix
    -- averaging identity on the orbit
    have havg : ∀ y : D.Object, D.Reaches x y →
        (D.moveCount : ℂ) * v y.val = ∑ j, v ((D.move j).symm y).val := by
      intro y _
      have h := congrFun hfix y.val
      rw [LA4_walk_mulVec, if_pos y.2] at h
      simp only [dif_pos y.2] at h
      have h2 : (D.moveCount : ℂ)⁻¹ * ∑ j, v ((D.move j).symm y).val = v y.val := by
        linear_combination 2 * h
      rw [← h2]
      try field_simp
    have hre := LA4_const D x (fun y => (v y.val).re) (by
      intro y hy
      have := congrArg Complex.re (havg y hy)
      simpa [Complex.re_sum] using this)
    have him := LA4_const D x (fun y => (v y.val).im) (by
      intro y hy
      have := congrArg Complex.im (havg y hy)
      simpa [Complex.im_sum] using this)
    have hconst : ∀ y : D.Object, D.Reaches x y → v y.val = v x.val := fun y hy =>
      Complex.ext (hre y hy) (him y hy)
    have hxo : x.val ∈ D.orbit x := (LA4_mem_orbit D x x).2 Relation.ReflTransGen.refl
    have hcard : (Real.sqrt ((D.orbit x).card : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (D.orbit x).card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hxo⟩
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    refine ⟨v x.val * (Real.sqrt ((D.orbit x).card : ℝ) : ℂ), ?_⟩
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, FiniteScheme.orbitVector, uniformVector]
    by_cases hy : y ∈ D.orbit x
    · rw [if_pos hy]
      have hg := LA4_orbit_sub D x hy
      have := hconst ⟨y, hg⟩ ((LA4_mem_orbit D x ⟨y, hg⟩).1 hy)
      simp only at this
      rw [this]; field_simp
    · rw [if_neg hy, hsupp y hy, mul_zero]
