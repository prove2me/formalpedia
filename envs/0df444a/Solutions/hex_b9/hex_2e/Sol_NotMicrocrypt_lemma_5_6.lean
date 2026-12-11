-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:15:46.377985+00:00
-- url     : https://prove2.me/submissions/5207a37b-f968-48a0-9a90-46d3ab908fa3

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

private def swapIndex {X : Type} (i : Bool × X × X) : Bool × X × X :=
  if i.1 then (i.1, i.2.2, i.2.1) else i

private theorem cswap_entry {X : Type} [DecidableEq X] (i j : Bool × X × X) :
    (cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ) i j =
      if j = swapIndex i then 1 else 0 := by
  rcases i with ⟨a, x, y⟩
  rcases j with ⟨b, u, v⟩
  cases a <;> cases b <;> simp [cswap, swapIndex] <;> congr 1
  · exact propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  · exact propext ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩

private theorem swap_density_entry {X : Type} [Fintype X] [DecidableEq X]
    (ρ : Matrix (X × X) (X × X) ℂ) (i j : Bool × X × X) :
    (cswap * swapInput ρ * cswapᴴ : Matrix (Bool × X × X) (Bool × X × X) ℂ) i j =
      (1 / 2 : ℂ) * ρ (swapIndex i).2 (swapIndex j).2 := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cswap_entry, swapInput,
    ite_mul, mul_ite]

private theorem rank_one_probability {I : Type} [Fintype I] (v w : I → ℂ)
    (M : Matrix I I ℂ) (hM : ∀ i j, M i j = (1 / 2 : ℂ) * (v i * star (v j))) :
    (1 / 2 : ℝ) * (star w ⬝ᵥ (M *ᵥ w)).re =
      (1 / 4 : ℝ) * ‖star w ⬝ᵥ v‖ ^ 2 := by
  have hfac : star w ⬝ᵥ (M *ᵥ w) =
      (1 / 2 : ℂ) * ((star w ⬝ᵥ v) * star (star w ⬝ᵥ v)) := by
    have hstar : star (star w ⬝ᵥ v) = ∑ j, star (v j) * w j := by
      simp [dotProduct, star_sum, star_mul, Pi.star_apply]
    rw [hstar]
    simp only [dotProduct, Matrix.mulVec, hM, Pi.star_apply]
    simp only [mul_assoc, ← Finset.mul_sum]
    set S : ℂ := ∑ j, star (v j) * w j
    calc
      _ = ∑ i, ((1 / 2 : ℂ) * S) * (star (w i) * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hfac, Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]
  ring

private theorem R_amplitude {X : Type} [Fintype X] [DecidableEq X]
    (ψ : X → ℂ) (q : X → ℝ) (a s : Bool) (x y : X) :
    R ψ q (a, s, x, y) = (1 / 8 : ℝ) *
      ‖ψ x * qsample q y + star ((sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I)) *
        (ψ y * qsample q x)‖ ^ 2 := by
  let v : Bool × X × X → ℂ := fun i => tensorVec ψ (qsample q) (swapIndex i).2
  let w := swapMeasVec a s x y
  unfold R swapLaw
  change (1 / 2 : ℝ) * (star w ⬝ᵥ
    ((cswap * swapInput (proj (tensorVec ψ (qsample q))) *
      (cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose) *ᵥ w)).re = _
  rw [rank_one_probability v w _ (fun i j => by
    rw [swap_density_entry]
    rfl)]
  have hinner : star w ⬝ᵥ v = (1 / (Real.sqrt 2 : ℂ)) *
      (ψ x * qsample q y + star ((sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I)) *
        (ψ y * qsample q x)) := by
    have hw (b : Bool) (z : X × X) :
        w (b, z) = if z = (x, y) then
          (if b then (sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I) /
            (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)) else 0 := by
      rcases z with ⟨u, v⟩
      simp [w, swapMeasVec]
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, hw, apply_ite star, star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_bool]
    simp [v, swapIndex, tensorVec]
    ring
  rw [hinner, norm_mul, mul_pow]
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem R_nonneg {X : Type} [Fintype X] [DecidableEq X]
    (ψ : X → ℂ) (q : X → ℝ) (z : Bool × Bool × X × X) : 0 ≤ R ψ q z := by
  obtain ⟨a, s, x, y⟩ := z
  rw [R_amplitude]
  positivity

private theorem sum_signs {X : Type} [Fintype X] [DecidableEq X]
    (ψ : X → ℂ) (q : X → ℝ) (hq : IsDist q) (a : Bool) (x y : X) :
    (∑ s : Bool, R ψ q (a, s, x, y)) =
      (basisDist ψ x * q y + basisDist ψ y * q x) / 4 := by
  let p := Complex.exp ((alphaOf a : ℂ) * Complex.I)
  let u := ψ x * qsample q y
  let v := star p * (ψ y * qsample q x)
  have hp : ‖star p‖ = 1 := by
    rw [norm_star]
    simp [p, Complex.norm_exp, Complex.mul_re]
  have hpairs : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hu : ‖u‖ ^ 2 = basisDist ψ x * q y := by
    simp [u, qsample, basisDist, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hq.1 y)]
  have hv : ‖v‖ ^ 2 = basisDist ψ y * q x := by
    change ‖star p * (ψ y * qsample q x)‖ ^ 2 = _
    rw [norm_mul, hp, one_mul]
    simp [qsample, basisDist, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hq.1 x)]
  simp only [Fintype.sum_bool, R_amplitude, sigmaOf, Bool.false_eq_true, if_false, if_true,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, star_neg, ← sub_eq_add_neg]
  change (1 / 8 : ℝ) * ‖u - v‖ ^ 2 + (1 / 8 : ℝ) * ‖u + v‖ ^ 2 = _
  linarith

private def marginalOrder (X : Type) : (X × (Bool × Bool × X)) ≃ (Bool × Bool × X × X) where
  toFun z := (z.2.1, z.2.2.1, z.1, z.2.2.2)
  invFun z := (z.2.2.1, z.1, z.2.1, z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem R_marginal {X : Type} [Fintype X] [DecidableEq X]
    (ψ : X → ℂ) (hψ : IsUnitVec ψ) (q : X → ℝ) (hq : IsDist q) (x : X) :
    (∑ i : Bool × Bool × X, R ψ q (marginalOrder X (x, i))) =
      (basisDist ψ x + q x) / 2 := by
  have hy (y : X) : (∑ a : Bool, ∑ s : Bool, R ψ q (a, s, x, y)) =
      (basisDist ψ x * q y + basisDist ψ y * q x) / 2 := by
    simp only [sum_signs ψ q hq, Fintype.sum_bool]
    ring
  show (∑ i : Bool × Bool × X, R ψ q (i.1, i.2.1, x, i.2.2)) = _
  -- Sum the signs and angle before summing over the last register.
  have hmass : ∑ y, basisDist ψ y = 1 := hψ
  calc
    _ = ∑ y : X, ∑ a : Bool, ∑ s : Bool, R ψ q (a, s, x, y) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
    _ = _ := by
      simp only [hy, div_eq_mul_inv, add_mul, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hmass, hq.2]
      ring

private theorem hell_le_of_sq_le {X : Type} [Fintype X] (P Q : X → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (h : (∑ x, (√(P x) - √(Q x)) ^ 2) ≤ c ^ 2) : hell P Q ≤ c := by
  unfold hell
  exact Real.sqrt_le_iff.mpr ⟨hc, h⟩

private theorem hell_triangle {X : Type} [Fintype X] (P Q S : X → ℝ) :
    hell P S ≤ hell P Q + hell Q S := by
  let v (A : X → ℝ) : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x => √(A x))
  have eq_dist (A B : X → ℝ) : hell A B = dist (v A) (v B) := by
    rw [hell, EuclideanSpace.dist_eq]
    simp [v, Real.dist_eq, sq_abs]
  simpa only [eq_dist] using dist_triangle (v P) (v Q) (v S)

private theorem marginal_fiber {I : Type} [Fintype I] (A B : I → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    (√(∑ i, A i) - √(∑ i, B i)) ^ 2 ≤ ∑ i, (√(A i) - √(B i)) ^ 2 := by
  have cs := Real.sum_sqrt_mul_sqrt_le Finset.univ hA hB
  have hsum : ∑ i, (√(A i) - √(B i)) ^ 2 =
      (∑ i, A i) + (∑ i, B i) - 2 * ∑ i, √(A i) * √(B i) := by
    calc
      _ = ∑ i, (A i + B i - 2 * (√(A i) * √(B i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sub_sq, Real.sq_sqrt (hA i), Real.sq_sqrt (hB i)]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, sub_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hA i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hB i)]
  linarith

private theorem hell_marginal_bound {X I : Type} [Fintype X] [Fintype I]
    (P Q : X × I → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z) :
    hell (fun x => ∑ i, P (x, i)) (fun x => ∑ i, Q (x, i)) ≤ hell P Q := by
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x _ => marginal_fiber _ _ (fun i => hP (x, i)) (fun i => hQ (x, i))

private theorem mix_abs_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |√((u + v) / 2) - √v| ≤ |√u - √v| ∧
      |√u - √v| ≤ 4 * |√((u + v) / 2) - √v| := by
  let a := √u
  let b := √v
  let m := √((u + v) / 2)
  change |m - b| ≤ |a - b| ∧ |a - b| ≤ 4 * |m - b|
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu
  have hb2 : b ^ 2 = v := Real.sq_sqrt hv
  have hm2 : m ^ 2 = (u + v) / 2 := Real.sq_sqrt (by positivity)
  have hnear : |m - b| ≤ |a - b| := by
    rcases le_total u v with h | h
    · have ham : a ≤ m := Real.sqrt_le_sqrt (by linarith)
      have hmb : m ≤ b := Real.sqrt_le_sqrt (by linarith)
      rw [abs_of_nonpos (by linarith : m - b ≤ 0), abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith
    · have hbm : b ≤ m := Real.sqrt_le_sqrt (by linarith)
      have hma : m ≤ a := Real.sqrt_le_sqrt (by linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ m - b), abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
  refine ⟨hnear, ?_⟩
  have hm_le : m ≤ a + b := by
    apply (sq_le_sq₀ hm (add_nonneg ha hb)).mp
    nlinarith [mul_nonneg ha hb]
  have hfactor : (a - b) * (a + b) = 2 * ((m - b) * (m + b)) := by
    nlinarith
  have habs := congrArg abs hfactor
  rw [abs_mul, abs_mul (2 : ℝ), abs_mul, abs_of_nonneg (add_nonneg ha hb),
    abs_of_nonneg (add_nonneg hm hb), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  by_cases h : 0 < a + b
  · apply (mul_le_mul_iff_of_pos_right h).mp
    rw [habs]
    calc
      2 * (|m - b| * (m + b)) = (2 * |m - b|) * (m + b) := by ring
      _ ≤ (2 * |m - b|) * (2 * (a + b)) := by
        gcongr
        linarith
      _ = (4 * |m - b|) * (a + b) := by ring
  · have haz : a = 0 := by linarith
    have hbz : b = 0 := by linarith
    rw [haz, hbz, sub_self, abs_zero]
    positivity

private theorem mix_hell_bounds {X : Type} [Fintype X] (P Q : X → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) :
    hell (fun x => (P x + Q x) / 2) Q ≤ hell P Q ∧
      hell P Q ≤ 4 * hell (fun x => (P x + Q x) / 2) Q := by
  constructor
  · apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun x _ => sq_le_sq.mpr (mix_abs_bounds (hP x) (hQ x)).1
  · apply hell_le_of_sq_le _ _ _ (by unfold hell; positivity)
    unfold hell
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := (mix_abs_bounds (hP x) (hQ x)).2
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
    simpa only [mul_pow, sq_abs] using hsq

theorem solution {X : Type} [Fintype X] [DecidableEq X] (ψ ϕ : X → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) (q : X → ℝ) (hq : IsDist q) :
    hell (basisDist ϕ) q ≤ 4 * (hell (R ψ q) (R ϕ q) + hell (basisDist ψ) q) := by
  let mp (χ : X → ℂ) (x : X) := (basisDist χ x + q x) / 2
  have hdist : hell (R ψ q ∘ marginalOrder X) (R ϕ q ∘ marginalOrder X) =
      hell (R ψ q) (R ϕ q) := by
    unfold hell
    congr 1
    exact Fintype.sum_equiv (marginalOrder X) _ _ (fun _ => rfl)
  have hmargin : hell (mp ϕ) (mp ψ) ≤ hell (R ψ q) (R ϕ q) := by
    have h := hell_marginal_bound (R ψ q ∘ marginalOrder X) (R ϕ q ∘ marginalOrder X)
      (fun z => R_nonneg ψ q _) (fun z => R_nonneg ϕ q _)
    have hsymm (A B : X → ℝ) : hell A B = hell B A := by
      unfold hell
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hsymm (mp ϕ) (mp ψ)]
    simpa only [Function.comp_apply, R_marginal ψ hψ q hq, R_marginal ϕ hϕ q hq, hdist] using h
  have hmix (χ : X → ℂ) := mix_hell_bounds (basisDist χ) q (fun x => sq_nonneg _) hq.1
  calc
    hell (basisDist ϕ) q ≤ 4 * hell (mp ϕ) q := (hmix ϕ).2
    _ ≤ 4 * (hell (R ψ q) (R ϕ q) + hell (basisDist ψ) q) := by
      exact mul_le_mul_of_nonneg_left
        ((hell_triangle _ (mp ψ) _).trans (add_le_add hmargin (hmix ψ).1)) (by norm_num)
