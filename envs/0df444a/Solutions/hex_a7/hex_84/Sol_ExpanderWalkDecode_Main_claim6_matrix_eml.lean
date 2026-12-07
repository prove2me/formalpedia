-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim6_matrix_eml
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:12:47.743615+00:00
-- url     : https://prove2.me/submissions/cb019b52-1843-465c-8f09-6be2f9f49ca1

import Mathlib
import Definitions.hex_0e.hex_96.Def_ExpanderWalkDecode_Main_Graphs

open scoped Matrix
open ExpanderWalkDecode.Main

-- Claim 13 (Vector EML), accepted proof inlined.

theorem claim13_sum_nbr {V P : Type} [Fintype V] [Fintype P] (G : RotGraph V P) (h : V → ℝ) :
    ∑ v, ∑ i, h (G.nbr v i) = (Fintype.card P : ℝ) * ∑ v, h v := by
  have e : ∑ x : V × P, h (G.rot x).1 = ∑ x : V × P, h x.1 :=
    Equiv.sum_comp (Function.Involutive.toPerm _ G.invol) (fun x => h x.1)
  rw [Fintype.sum_prod_type] at e
  simp only [RotGraph.nbr]
  rw [e, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]

theorem claim13_vector_eml' {V P : Type} [Fintype V] [Nonempty V] [Fintype P] [Nonempty P] {D : ℕ}
    (G : RotGraph V P) (lam : ℝ) (hpos : 0 < lam) (hG : G.IsExpander lam) (f g : V → Fin D → ℝ) :
    |(avg fun vi : V × P => f vi.1 ⬝ᵥ g (G.nbr vi.1 vi.2)) - avg f ⬝ᵥ avg g| ≤
      lam * Real.sqrt ((avg fun v => f v ⬝ᵥ f v) - avg f ⬝ᵥ avg f)
        * Real.sqrt ((avg fun v => g v ⬝ᵥ g v) - avg g ⬝ᵥ avg g) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set d : ℝ := (Fintype.card P : ℝ) with hddef
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set μ : Fin D → ℝ := fun k => N⁻¹ * ∑ v, f v k with hμ
  set ν : Fin D → ℝ := fun k => N⁻¹ * ∑ v, g v k with hν
  have hsf : ∀ k, ∑ v, f v k = N * μ k := fun k => by
    simp only [hμ]; field_simp
  have hsg : ∀ k, ∑ v, g v k = N * ν k := fun k => by
    simp only [hν]; field_simp
  have havgf : avg f = μ := by
    ext k; simp [avg, Finset.sum_apply, hμ, N]
  have havgg : avg g = ν := by
    ext k; simp [avg, Finset.sum_apply, hν, N]
  set x : Fin D → V → ℝ := fun k v => f v k - μ k with hx
  set y : Fin D → V → ℝ := fun k v => g v k - ν k with hy
  have hx0 : ∀ k, ∑ v, x k v = 0 := fun k => by
    simp [hx, Finset.sum_sub_distrib, hsf, N]
  have hy0 : ∀ k, ∑ v, y k v = 0 := fun k => by
    simp [hy, Finset.sum_sub_distrib, hsg, N]
  -- the centred bilinear form, per coordinate
  have hkey : ∀ k, ∑ v, x k v * G.adj (y k) v
      = d⁻¹ * ∑ v, ∑ i, f v k * g (G.nbr v i) k - N * μ k * ν k := fun k => by
    have e1 : ∑ v, x k v * G.adj (y k) v
        = d⁻¹ * ∑ v, ∑ i, (f v k - μ k) * (g (G.nbr v i) k - ν k) := by
      simp only [RotGraph.adj, hx, hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ v, ∑ i, (f v k - μ k) * (g (G.nbr v i) k - ν k)
        = ∑ v, ∑ i, f v k * g (G.nbr v i) k - ν k * (d * ∑ v, f v k)
          - μ k * ∑ v, ∑ i, g (G.nbr v i) k + N * d * μ k * ν k := by
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef, ← hddef]
      have : ∀ v, ∑ i : P, f v k * ν k = d * (f v k * ν k) := fun v => by
        simp [Finset.sum_const, Finset.card_univ, hddef]
      simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [e1, e2, claim13_sum_nbr G (fun v => g v k), hsf, hsg]
    field_simp
    ring
  have hlhs : (avg fun vi : V × P => f vi.1 ⬝ᵥ g (G.nbr vi.1 vi.2)) - avg f ⬝ᵥ avg g
      = N⁻¹ * ∑ k, ∑ v, x k v * G.adj (y k) v := by
    have h1 : (avg fun vi : V × P => f vi.1 ⬝ᵥ g (G.nbr vi.1 vi.2))
        = (N * d)⁻¹ * ∑ k, ∑ v, ∑ i, f v k * g (G.nbr v i) k := by
      simp only [avg, Fintype.card_prod, Nat.cast_mul, ← hNdef, ← hddef, smul_eq_mul, dotProduct,
        Fintype.sum_prod_type]
      congr 1
      exact (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans Finset.sum_comm
    have h2 : avg f ⬝ᵥ avg g = ∑ k, μ k * ν k := by rw [havgf, havgg]; rfl
    rw [h1, h2, Finset.sum_congr rfl fun k _ => hkey k]
    simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    field_simp
  have hvar : ∀ h : V → Fin D → ℝ, ∑ k, ∑ v, (h v k - N⁻¹ * ∑ w, h w k) ^ 2
      = N * ((avg fun v => h v ⬝ᵥ h v) - avg h ⬝ᵥ avg h) := fun h => by
    have hav : avg h = fun k => N⁻¹ * ∑ v, h v k := by
      ext k; simp [avg, Finset.sum_apply, N]
    have per : ∀ k, ∑ v, (h v k - N⁻¹ * ∑ w, h w k) ^ 2
        = ∑ v, h v k * h v k - N⁻¹ * (∑ w, h w k) ^ 2 := fun k => by
      set c := N⁻¹ * ∑ w, h w k with hc
      have e : ∀ v, (h v k - c) ^ 2 = h v k * h v k - (2 * c) * h v k + c ^ 2 := fun v => by ring
      rw [Finset.sum_congr rfl fun v _ => e v]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
      rw [hc]
      field_simp
      ring
    have hB : ∑ k, N⁻¹ * (∑ w, h w k) ^ 2
        = N * ∑ k, (N⁻¹ * ∑ w, h w k) * (N⁻¹ * ∑ w, h w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [Finset.sum_congr rfl fun k _ => per k, Finset.sum_sub_distrib, Finset.sum_comm, hB, hav]
    simp only [avg, dotProduct, smul_eq_mul, ← hNdef]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hA := hvar f
  have hB := hvar g
  -- per-coordinate expander bound and Cauchy–Schwarz over `Fin D`
  set a : Fin D → ℝ := fun k => Real.sqrt (∑ v, x k v ^ 2)
  set b : Fin D → ℝ := fun k => Real.sqrt (∑ v, y k v ^ 2)
  have hcoord : ∀ k, |∑ v, x k v * G.adj (y k) v| ≤ lam * (a k * b k) := fun k => by
    rw [← mul_assoc]; exact hG _ _ (hx0 k) (hy0 k)
  have hsum : |∑ k, ∑ v, x k v * G.adj (y k) v| ≤ lam * ∑ k, a k * b k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hcoord k
  have hcs : ∑ k, a k * b k ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, b k ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have ha2 : ∑ k, a k ^ 2 = ∑ k, ∑ v, x k v ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt ?_
    exact Finset.sum_nonneg fun v _ => sq_nonneg _
  have hb2 : ∑ k, b k ^ 2 = ∑ k, ∑ v, y k v ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt ?_
    exact Finset.sum_nonneg fun v _ => sq_nonneg _
  have hxA : ∑ k, ∑ v, x k v ^ 2 = N * ((avg fun v => f v ⬝ᵥ f v) - avg f ⬝ᵥ avg f) := hA
  have hyB : ∑ k, ∑ v, y k v ^ 2 = N * ((avg fun v => g v ⬝ᵥ g v) - avg g ⬝ᵥ avg g) := hB
  rw [ha2, hxA] at hcs
  rw [hb2, hyB] at hcs
  rw [Real.sqrt_mul hN.le, Real.sqrt_mul hN.le] at hcs
  rw [hlhs, abs_mul, abs_inv, abs_of_pos hN]
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  calc N⁻¹ * |∑ k, ∑ v, x k v * G.adj (y k) v|
      ≤ N⁻¹ * (lam * ∑ k, a k * b k) := by gcongr
    _ ≤ N⁻¹ * (lam * (Real.sqrt N * Real.sqrt ((avg fun v => f v ⬝ᵥ f v) - avg f ⬝ᵥ avg f)
          * (Real.sqrt N * Real.sqrt ((avg fun v => g v ⬝ᵥ g v) - avg g ⬝ᵥ avg g)))) := by
        gcongr
    _ = lam * Real.sqrt ((avg fun v => f v ⬝ᵥ f v) - avg f ⬝ᵥ avg f)
          * Real.sqrt ((avg fun v => g v ⬝ᵥ g v) - avg g ⬝ᵥ avg g) := by
        have : N⁻¹ * (Real.sqrt N * Real.sqrt N) = 1 := by rw [hsN]; field_simp
        linear_combination (lam * Real.sqrt ((avg fun v => f v ⬝ᵥ f v) - avg f ⬝ᵥ avg f)
          * Real.sqrt ((avg fun v => g v ⬝ᵥ g v) - avg g ⬝ᵥ avg g)) * this

theorem claim6_avg_map {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (L : M →ₗ[ℝ] N) (h : ι → M) : L (avg h) = avg fun i => L (h i) := by
  simp [avg, map_sum]

/-- `A ↦ A *ᵥ x` as a linear map on matrices. -/
def claim6_mulVecL {D : ℕ} (x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] (Fin D → ℝ) where
  toFun A := A *ᵥ x
  map_add' A B := Matrix.add_mulVec A B x
  map_smul' c A := Matrix.smul_mulVec c A x

/-- `A ↦ x ⬝ᵥ (A *ᵥ y)` as a linear functional on matrices. -/
def claim6_bilL {D : ℕ} (x y : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] ℝ where
  toFun A := x ⬝ᵥ (A *ᵥ y)
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by simp [Matrix.smul_mulVec, dotProduct_smul]

theorem claim6_dot {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

theorem claim6_normsq {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) :
    WithLp.ofLp w ⬝ᵥ WithLp.ofLp w = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

open scoped Matrix.Norms.L2Operator in
theorem claim6_quad {D : ℕ} (S : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ ‖S‖ * (x ⬝ᵥ x) := by
  have h1 := Matrix.inner_toEuclideanCLM S (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  simp only [WithLp.ofLp_toLp] at h1
  have hxx := claim6_normsq (WithLp.toLp 2 x)
  simp only [WithLp.ofLp_toLp] at hxx
  rw [← h1, hxx]
  calc _ ≤ ‖WithLp.toLp 2 x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S (WithLp.toLp 2 x)‖ :=
        real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖S‖ * ‖WithLp.toLp 2 x‖) := by
        gcongr
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm _
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
theorem solution {V P : Type} [Fintype V] [Nonempty V] [Fintype P] [Nonempty P] {D : ℕ}
    (G : RotGraph V P) (lam : ℝ) (hpos : 0 < lam) (hG : G.IsExpander lam) (f g : V → Matrix (Fin D) (Fin D) ℝ) :
    opNorm ((avg fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2)) - (avg f)ᵀ * avg g) ≤
      lam * Real.sqrt (opNorm ((avg fun v => (f v)ᵀ * f v) - (avg f)ᵀ * avg f))
        * Real.sqrt (opNorm ((avg fun v => (g v)ᵀ * g v) - (avg g)ᵀ * avg g)) := by
  set C := (avg fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2)) - (avg f)ᵀ * avg g with hC
  set Sf := (avg fun v => (f v)ᵀ * f v) - (avg f)ᵀ * avg f with hSf
  set Sg := (avg fun v => (g v)ᵀ * g v) - (avg g)ᵀ * avg g with hSg
  set K := lam * Real.sqrt (opNorm Sf) * Real.sqrt (opNorm Sg) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the centred second moment of `v ↦ h v *ᵥ z` is the quadratic form of `Σ_h`
  have hvar : ∀ (h : V → Matrix (Fin D) (Fin D) ℝ) (z : Fin D → ℝ),
      (avg fun v => (h v *ᵥ z) ⬝ᵥ (h v *ᵥ z)) - avg (fun v => h v *ᵥ z) ⬝ᵥ avg (fun v => h v *ᵥ z)
        = z ⬝ᵥ (((avg fun v => (h v)ᵀ * h v) - (avg h)ᵀ * avg h) *ᵥ z) := by
    intro h z
    have hz : avg (fun v => h v *ᵥ z) = avg h *ᵥ z := (claim6_avg_map (claim6_mulVecL z) h).symm
    have hb := claim6_avg_map (claim6_bilL z z) (fun v => (h v)ᵀ * h v)
    simp only [claim6_bilL, LinearMap.coe_mk, AddHom.coe_mk] at hb
    rw [hz, Matrix.sub_mulVec, dotProduct_sub, hb]
    simp only [claim6_dot]
  -- bilinear bound from Claim 13
  have hbil : ∀ x y : Fin D → ℝ, |x ⬝ᵥ (C *ᵥ y)| ≤
      K * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
    intro x y
    have h13 := claim13_vector_eml' G lam hpos hG (fun v => f v *ᵥ x) (fun v => g v *ᵥ y)
    have hF : avg (fun v => f v *ᵥ x) = avg f *ᵥ x := (claim6_avg_map (claim6_mulVecL x) f).symm
    have hG' : avg (fun v => g v *ᵥ y) = avg g *ᵥ y := (claim6_avg_map (claim6_mulVecL y) g).symm
    have hb := claim6_avg_map (claim6_bilL x y) (fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2))
    simp only [claim6_bilL, LinearMap.coe_mk, AddHom.coe_mk] at hb
    have hlhs : (avg fun vi : V × P => (f vi.1 *ᵥ x) ⬝ᵥ (g (G.nbr vi.1 vi.2) *ᵥ y))
        - avg (fun v => f v *ᵥ x) ⬝ᵥ avg (fun v => g v *ᵥ y) = x ⬝ᵥ (C *ᵥ y) := by
      rw [hF, hG', hC, Matrix.sub_mulVec, dotProduct_sub, hb]
      simp only [claim6_dot]
    rw [hlhs, hvar f x, hvar g y] at h13
    refine h13.trans ?_
    have hqf : Real.sqrt (x ⬝ᵥ (Sf *ᵥ x)) ≤ Real.sqrt (opNorm Sf) * Real.sqrt (x ⬝ᵥ x) := by
      rw [← Real.sqrt_mul (show (0:ℝ) ≤ opNorm _ from norm_nonneg _)]
      exact Real.sqrt_le_sqrt (claim6_quad Sf x)
    have hqg : Real.sqrt (y ⬝ᵥ (Sg *ᵥ y)) ≤ Real.sqrt (opNorm Sg) * Real.sqrt (y ⬝ᵥ y) := by
      rw [← Real.sqrt_mul (show (0:ℝ) ≤ opNorm _ from norm_nonneg _)]
      exact Real.sqrt_le_sqrt (claim6_quad Sg y)
    calc lam * Real.sqrt (x ⬝ᵥ (Sf *ᵥ x)) * Real.sqrt (y ⬝ᵥ (Sg *ᵥ y))
        ≤ lam * (Real.sqrt (opNorm Sf) * Real.sqrt (x ⬝ᵥ x))
            * (Real.sqrt (opNorm Sg) * Real.sqrt (y ⬝ᵥ y)) := by gcongr
      _ = K * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by rw [hK]; ring
  -- operator norm from the bilinear bound
  show ‖C‖ ≤ K
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun y => ?_
  set w := Matrix.toEuclideanCLM (𝕜 := ℝ) C y with hw
  have hwo : WithLp.ofLp w = C *ᵥ WithLp.ofLp y := Matrix.ofLp_toEuclideanCLM C y
  have hb := hbil (WithLp.ofLp w) (WithLp.ofLp y)
  rw [← hwo, claim6_normsq, claim6_normsq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), abs_of_nonneg (sq_nonneg _)] at hb
  have h0 := norm_nonneg w
  have h1 := norm_nonneg y
  nlinarith [mul_nonneg hK0 h1]
