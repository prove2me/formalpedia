-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim15_inner_matrix_eml
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:30:17.153498+00:00
-- url     : https://prove2.me/submissions/c5b82fa9-fd5b-4a3d-9593-815c386de4a0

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


theorem claim6_hvar {V : Type} [Fintype V] {D : ℕ} (h : V → Matrix (Fin D) (Fin D) ℝ)
    (z : Fin D → ℝ) :
    (avg fun v => (h v *ᵥ z) ⬝ᵥ (h v *ᵥ z)) - avg (fun v => h v *ᵥ z) ⬝ᵥ avg (fun v => h v *ᵥ z)
      = z ⬝ᵥ (((avg fun v => (h v)ᵀ * h v) - (avg h)ᵀ * avg h) *ᵥ z) := by
  have hz : avg (fun v => h v *ᵥ z) = avg h *ᵥ z := (claim6_avg_map (claim6_mulVecL z) h).symm
  have hb := claim6_avg_map (claim6_bilL z z) (fun v => (h v)ᵀ * h v)
  simp only [claim6_bilL, LinearMap.coe_mk, AddHom.coe_mk] at hb
  rw [hz, Matrix.sub_mulVec, dotProduct_sub, hb]
  simp only [claim6_dot]

-- Claim 6 in bilinear form, with the per-vector variances on the right.
theorem claim6_bil {V P : Type} [Fintype V] [Nonempty V] [Fintype P] [Nonempty P] {D : ℕ}
    (G : RotGraph V P) (lam : ℝ) (hpos : 0 < lam) (hG : G.IsExpander lam)
    (f g : V → Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    |x ⬝ᵥ (((avg fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2)) - (avg f)ᵀ * avg g) *ᵥ y)| ≤
      lam * Real.sqrt ((avg fun v => (f v *ᵥ x) ⬝ᵥ (f v *ᵥ x))
          - avg (fun v => f v *ᵥ x) ⬝ᵥ avg (fun v => f v *ᵥ x))
        * Real.sqrt ((avg fun v => (g v *ᵥ y) ⬝ᵥ (g v *ᵥ y))
          - avg (fun v => g v *ᵥ y) ⬝ᵥ avg (fun v => g v *ᵥ y)) := by
  have h13 := claim13_vector_eml' G lam hpos hG (fun v => f v *ᵥ x) (fun v => g v *ᵥ y)
  have hF : avg (fun v => f v *ᵥ x) = avg f *ᵥ x := (claim6_avg_map (claim6_mulVecL x) f).symm
  have hG' : avg (fun v => g v *ᵥ y) = avg g *ᵥ y := (claim6_avg_map (claim6_mulVecL y) g).symm
  have hb := claim6_avg_map (claim6_bilL x y) (fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2))
  simp only [claim6_bilL, LinearMap.coe_mk, AddHom.coe_mk] at hb
  have hlhs : (avg fun vi : V × P => (f vi.1 *ᵥ x) ⬝ᵥ (g (G.nbr vi.1 vi.2) *ᵥ y))
      - avg (fun v => f v *ᵥ x) ⬝ᵥ avg (fun v => g v *ᵥ y)
      = x ⬝ᵥ (((avg fun vi : V × P => (f vi.1)ᵀ * g (G.nbr vi.1 vi.2)) - (avg f)ᵀ * avg g) *ᵥ y) := by
    rw [hF, hG', Matrix.sub_mulVec, dotProduct_sub, hb]
    simp only [claim6_dot]
  rw [hlhs] at h13
  exact h13

theorem c15_avg_prod {α β M : Type} [Fintype α] [Fintype β] [AddCommGroup M] [Module ℝ M]
    (h : α × β → M) : avg h = avg fun a => avg fun b => h (a, b) := by
  simp only [avg, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, Fintype.card_prod,
    Nat.cast_mul, mul_inv]

theorem c15_avg_sub_const {ι M : Type} [Fintype ι] [Nonempty ι] [AddCommGroup M] [Module ℝ M]
    (h : ι → M) (c : M) : (avg fun i => h i - c) = avg h - c := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

theorem c15_avg_sub {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M] (h k : ι → M) :
    (avg fun i => h i - k i) = avg h - avg k := by
  simp only [avg, Finset.sum_sub_distrib, smul_sub]

theorem c15_avg_le {ι : Type} [Fintype ι] (h k : ι → ℝ) (hk : ∀ i, h i ≤ k i) : avg h ≤ avg k := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hk i) (by positivity)

theorem c15_abs_avg {ι : Type} [Fintype ι] (h : ι → ℝ) : |avg h| ≤ avg fun i => |h i| := by
  simp only [avg, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem c15_avg_mul_left {ι : Type} [Fintype ι] (c : ℝ) (h : ι → ℝ) :
    (avg fun i => c * h i) = c * avg h := by
  simp only [avg, smul_eq_mul, ← Finset.mul_sum]; ring

theorem c15_cs {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (avg fun i => Real.sqrt (p i) * Real.sqrt (q i)) ≤ Real.sqrt (avg p) * Real.sqrt (avg q) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (q i))
  simp only [Real.sq_sqrt (hp _), Real.sq_sqrt (hq _)] at hcs
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [avg, smul_eq_mul]
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
  calc c * ∑ i, Real.sqrt (p i) * Real.sqrt (q i)
      ≤ c * (Real.sqrt (∑ i, p i) * Real.sqrt (∑ i, q i)) := mul_le_mul_of_nonneg_left hcs hc
    _ = _ := by
        linear_combination (Real.sqrt (∑ i, p i) * Real.sqrt (∑ i, q i))
          * (Real.mul_self_sqrt hc).symm

/-- `w ↦ w ⬝ᵥ z` as a linear functional. -/
def c15_dotL {D : ℕ} (z : Fin D → ℝ) : (Fin D → ℝ) →ₗ[ℝ] ℝ where
  toFun w := w ⬝ᵥ z
  map_add' a b := add_dotProduct a b z
  map_smul' c a := smul_dotProduct c a z

theorem c15_var_nonneg {ι : Type} [Fintype ι] [Nonempty ι] {D : ℕ} (v : ι → Fin D → ℝ) :
    avg v ⬝ᵥ avg v ≤ avg fun i => v i ⬝ᵥ v i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hl := claim6_avg_map (c15_dotL (avg v)) v
  simp only [c15_dotL, LinearMap.coe_mk, AddHom.coe_mk] at hl
  have hs : ∀ i, (v i - avg v) ⬝ᵥ (v i - avg v)
      = (v i ⬝ᵥ v i - 2 * (v i ⬝ᵥ avg v)) + avg v ⬝ᵥ avg v := fun i => by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (avg v) (v i)]; ring
  have h0 : 0 ≤ ∑ i, (v i - avg v) ⬝ᵥ (v i - avg v) :=
    Finset.sum_nonneg fun i _ => by
      simp only [dotProduct]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have hl' : ∑ i, v i ⬝ᵥ avg v = (Fintype.card ι : ℝ) * (avg v ⬝ᵥ avg v) := by
    rw [hl]; simp only [avg, smul_eq_mul]; field_simp
  rw [hl'] at h0
  simp only [avg, smul_eq_mul] at h0 ⊢
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_inv_mul_iff₀ hpos]; linarith

theorem c15_avg_var_le {A Bv : Type} [Fintype A] [Nonempty A] [Fintype Bv] [Nonempty Bv] {D : ℕ}
    (h : A → Bv → Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    (avg fun a => (avg fun b => (h a b *ᵥ x) ⬝ᵥ (h a b *ᵥ x))
        - avg (fun b => h a b *ᵥ x) ⬝ᵥ avg (fun b => h a b *ᵥ x)) ≤
      x ⬝ᵥ (((avg fun ab : A × Bv => (h ab.1 ab.2)ᵀ * h ab.1 ab.2)
        - (avg fun ab : A × Bv => h ab.1 ab.2)ᵀ * avg fun ab : A × Bv => h ab.1 ab.2) *ᵥ x) := by
  have hv := claim6_hvar (fun ab : A × Bv => h ab.1 ab.2) x
  beta_reduce at hv
  rw [← hv]
  have e1 : (avg fun ab : A × Bv => (h ab.1 ab.2 *ᵥ x) ⬝ᵥ (h ab.1 ab.2 *ᵥ x))
      = avg fun a => avg fun b => (h a b *ᵥ x) ⬝ᵥ (h a b *ᵥ x) := c15_avg_prod _
  have e2 : avg (fun ab : A × Bv => h ab.1 ab.2 *ᵥ x) = avg fun a => avg fun b => h a b *ᵥ x :=
    c15_avg_prod _
  rw [e1, e2, c15_avg_sub]
  have := c15_var_nonneg fun a => avg fun b => h a b *ᵥ x
  linarith

open scoped Matrix.Norms.L2Operator in
theorem solution {A Bv P : Type} [Fintype A] [Nonempty A] [Fintype Bv] [Nonempty Bv]
    [Fintype P] [Nonempty P] {D : ℕ} (B : RotGraph Bv P) (lamB : ℝ) (hpos : 0 < lamB) (hB : B.IsExpander lamB)
    (f g : A → Bv → Matrix (Fin D) (Fin D) ℝ) :
    opNorm (avg fun abi : A × Bv × P =>
        (f abi.1 abi.2.1)ᵀ * g abi.1 (B.nbr abi.2.1 abi.2.2)
          - (avg fun b => f abi.1 b)ᵀ * avg fun b => g abi.1 b) ≤
      lamB * Real.sqrt (opNorm ((avg fun ab : A × Bv => (f ab.1 ab.2)ᵀ * f ab.1 ab.2)
          - (avg fun ab : A × Bv => f ab.1 ab.2)ᵀ * avg fun ab : A × Bv => f ab.1 ab.2))
        * Real.sqrt (opNorm ((avg fun ab : A × Bv => (g ab.1 ab.2)ᵀ * g ab.1 ab.2)
          - (avg fun ab : A × Bv => g ab.1 ab.2)ᵀ * avg fun ab : A × Bv => g ab.1 ab.2)) := by
  set C := avg fun abi : A × Bv × P =>
        (f abi.1 abi.2.1)ᵀ * g abi.1 (B.nbr abi.2.1 abi.2.2)
          - (avg fun b => f abi.1 b)ᵀ * avg fun b => g abi.1 b with hC
  set Sf := (avg fun ab : A × Bv => (f ab.1 ab.2)ᵀ * f ab.1 ab.2)
          - (avg fun ab : A × Bv => f ab.1 ab.2)ᵀ * avg fun ab : A × Bv => f ab.1 ab.2 with hSf
  set Sg := (avg fun ab : A × Bv => (g ab.1 ab.2)ᵀ * g ab.1 ab.2)
          - (avg fun ab : A × Bv => g ab.1 ab.2)ᵀ * avg fun ab : A × Bv => g ab.1 ab.2 with hSg
  set K := lamB * Real.sqrt (opNorm Sf) * Real.sqrt (opNorm Sg) with hK
  have hK0 : 0 ≤ K := by positivity
  -- `C` is the average over `a` of the Claim 6 matrices of `f a`, `g a`
  set Ca : A → Matrix (Fin D) (Fin D) ℝ := fun a =>
    (avg fun bi : Bv × P => (f a bi.1)ᵀ * g a (B.nbr bi.1 bi.2)) - (avg (f a))ᵀ * avg (g a)
    with hCa
  have hCavg : C = avg Ca := by
    rw [hC, c15_avg_prod]
    congr 1
    funext a
    show (avg fun bi : Bv × P => (f a bi.1)ᵀ * g a (B.nbr bi.1 bi.2) - (avg (f a))ᵀ * avg (g a))
      = Ca a
    exact c15_avg_sub_const (fun bi : Bv × P => (f a bi.1)ᵀ * g a (B.nbr bi.1 bi.2)) _
  set pv : (A → Bv → Matrix (Fin D) (Fin D) ℝ) → (Fin D → ℝ) → A → ℝ := fun h z a =>
    (avg fun b => (h a b *ᵥ z) ⬝ᵥ (h a b *ᵥ z)) - avg (fun b => h a b *ᵥ z) ⬝ᵥ avg (fun b => h a b *ᵥ z)
    with hpv
  have hpv0 : ∀ h z a, 0 ≤ pv h z a := fun h z a =>
    sub_nonneg.mpr (c15_var_nonneg fun b => h a b *ᵥ z)
  have hbil : ∀ x y : Fin D → ℝ, |x ⬝ᵥ (C *ᵥ y)| ≤
      K * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
    intro x y
    have hb := claim6_avg_map (claim6_bilL x y) Ca
    simp only [claim6_bilL, LinearMap.coe_mk, AddHom.coe_mk] at hb
    have hqf : Real.sqrt (x ⬝ᵥ (Sf *ᵥ x)) ≤ Real.sqrt (opNorm Sf) * Real.sqrt (x ⬝ᵥ x) := by
      rw [← Real.sqrt_mul (show (0:ℝ) ≤ opNorm _ from norm_nonneg _)]
      exact Real.sqrt_le_sqrt (claim6_quad Sf x)
    have hqg : Real.sqrt (y ⬝ᵥ (Sg *ᵥ y)) ≤ Real.sqrt (opNorm Sg) * Real.sqrt (y ⬝ᵥ y) := by
      rw [← Real.sqrt_mul (show (0:ℝ) ≤ opNorm _ from norm_nonneg _)]
      exact Real.sqrt_le_sqrt (claim6_quad Sg y)
    rw [hCavg, hb]
    calc |avg fun a => x ⬝ᵥ (Ca a *ᵥ y)|
        ≤ avg fun a => |x ⬝ᵥ (Ca a *ᵥ y)| := c15_abs_avg _
      _ ≤ avg fun a => lamB * (Real.sqrt (pv f x a) * Real.sqrt (pv g y a)) :=
          c15_avg_le _ _ fun a => by
            rw [← mul_assoc]; exact claim6_bil B lamB hpos hB (f a) (g a) x y
      _ = lamB * avg fun a => Real.sqrt (pv f x a) * Real.sqrt (pv g y a) := c15_avg_mul_left _ _
      _ ≤ lamB * (Real.sqrt (avg (pv f x)) * Real.sqrt (avg (pv g y))) := by
          gcongr
          exact c15_cs _ _ (hpv0 f x) (hpv0 g y)
      _ ≤ lamB * (Real.sqrt (x ⬝ᵥ (Sf *ᵥ x)) * Real.sqrt (y ⬝ᵥ (Sg *ᵥ y))) := by
          gcongr
          · exact c15_avg_var_le f x
          · exact c15_avg_var_le g y
      _ ≤ lamB * ((Real.sqrt (opNorm Sf) * Real.sqrt (x ⬝ᵥ x))
            * (Real.sqrt (opNorm Sg) * Real.sqrt (y ⬝ᵥ y))) := by gcongr
      _ = K * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by rw [hK]; ac_rfl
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
