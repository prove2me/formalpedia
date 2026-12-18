-- Prove2me | solution 1 for ClassicalSimQ.corollary_C_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:44:05.541498+00:00
-- url     : https://prove2.me/submissions/f0c28491-eb0e-49c6-be95-279955436b85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_52.hex_40.Def_ClassicalSimQ_FamilySim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity
import Theorems.hex_ac.hex_45.Thm_ClassicalSimQ_lemma_B_2

open ClassicalSimQ MeasureTheory Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace ThmC5

/-! ### Rays of unit vectors and the fidelity of `(X(W), Y_t(W))` -/

lemma rayOf_unit {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : star z ⬝ᵥ z = 1) :
    (rayOf z).1 = vecMulVec z (star z) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  simp [rayOf, hz0, projOf, hz]

lemma unitary_dot (W : unitaryGroup (Fin 4) ℂ) (v w : Fin 4 → ℂ) :
    star ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v) ⬝ᵥ ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w) =
      star v ⬝ᵥ w := by
  have hW : (W : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * (W : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    have := mem_unitaryGroup_iff'.mp W.2
    rwa [star_eq_conjTranspose] at this
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hW, vecMul_one]

/-- The vector `√t |0⟩ + √(1−t) |1⟩`. -/
noncomputable def wvec (t : ℝ) : Fin 4 → ℂ :=
  ((Real.sqrt t : ℝ) : ℂ) • ket0 3 + ((Real.sqrt (1 - t) : ℝ) : ℂ) • ket1

lemma wvec_norm (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : star (wvec t) ⬝ᵥ wvec t = 1 := by
  simp only [wvec, ket0, ket1, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul]
  simp
  have h1 : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
  have h2 : (Real.sqrt (1 - t) : ℂ) * (Real.sqrt (1 - t) : ℂ) = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  rw [h1, h2]
  push_cast
  ring

lemma ket0_norm : star (ket0 3) ⬝ᵥ ket0 3 = 1 := by
  simp [ket0, dotProduct, Pi.single_apply]

lemma ket0_wvec (t : ℝ) : star (ket0 3) ⬝ᵥ wvec t = ((Real.sqrt t : ℝ) : ℂ) := by
  simp [ket0, ket1, wvec, dotProduct, Pi.single_apply]

lemma wvec_ket0 (t : ℝ) : star (wvec t) ⬝ᵥ ket0 3 = ((Real.sqrt t : ℝ) : ℂ) := by
  simp [ket0, ket1, wvec, dotProduct, Pi.single_apply]

lemma Xray_val (W : unitaryGroup (Fin 4) ℂ) :
    (Xray W).1 = vecMulVec ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3)
      (star ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3)) :=
  rayOf_unit _ (by rw [unitary_dot, ket0_norm])

lemma Yray_val (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (W : unitaryGroup (Fin 4) ℂ) :
    (Yray t W).1 = vecMulVec ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ wvec t)
      (star ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ wvec t)) :=
  rayOf_unit _ (by rw [unitary_dot]; exact wvec_norm t ht0 ht1)

lemma fid_XY (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (W : unitaryGroup (Fin 4) ℂ) :
    fid (Xray W) (Yray t W) = t := by
  unfold fid
  rw [Xray_val, Yray_val t ht0 ht1, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul,
    trace_vecMulVec, unitary_dot, dotProduct_comm ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3),
    unitary_dot, ket0_wvec, wvec_ket0, smul_eq_mul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht0, Complex.ofReal_re]

lemma Xray_cont : Continuous Xray := by
  apply continuous_induced_rng.mpr
  have : (Subtype.val ∘ Xray) = fun W : unitaryGroup (Fin 4) ℂ =>
      vecMulVec ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3)
        (star ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3)) := by
    funext W; exact Xray_val W
  rw [this]
  have hv : Continuous fun W : unitaryGroup (Fin 4) ℂ => (W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ket0 3 :=
    continuous_subtype_val.matrix_mulVec continuous_const
  exact Continuous.matrix_vecMulVec hv (continuous_star.comp hv)

lemma Yray_cont (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Continuous (Yray t) := by
  apply continuous_induced_rng.mpr
  have : (Subtype.val ∘ Yray t) = fun W : unitaryGroup (Fin 4) ℂ =>
      vecMulVec ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ wvec t)
        (star ((W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ wvec t)) := by
    funext W; exact Yray_val t ht0 ht1 W
  rw [this]
  have hv : Continuous fun W : unitaryGroup (Fin 4) ℂ => (W : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ wvec t :=
    continuous_subtype_val.matrix_mulVec continuous_const
  exact Continuous.matrix_vecMulVec hv (continuous_star.comp hv)

/-! ### The Bell statistics of the family `(256)` on `|Φ_d⟩` -/

lemma maxEnt_trace (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (ObliviousRSP.maxEnt (Fin d) * (A ⊗ₖ B)).trace =
      ((d : ℂ))⁻¹ * ∑ i : Fin d, ∑ k : Fin d, A k i * B k i := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, ObliviousRSP.maxEnt, Matrix.of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Fintype.card_fin]
  simp [ite_and, Finset.mul_sum]

lemma sum_embed {k : ℕ} (g : Fin 4 → ℂ) :
    ∑ i : Fin (4 + k), (if h : (i : ℕ) < 4 then g ⟨i, h⟩ else 0) = ∑ j : Fin 4, g j := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ j : Fin 4, (if h : ((Fin.castAdd k j : Fin (4 + k)) : ℕ) < 4 then
      g ⟨(Fin.castAdd k j : Fin (4 + k)), h⟩ else 0) = g j := by
    intro j
    rw [dif_pos (by simp)]
    rfl
  have h2 : ∀ j : Fin k, (if h : ((Fin.natAdd 4 j : Fin (4 + k)) : ℕ) < 4 then
      g ⟨(Fin.natAdd 4 j : Fin (4 + k)), h⟩ else 0) = 0 := by
    intro j
    rw [dif_neg (by simp)]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

/-- `⟨Φ_d| P_x̄ ⊗ P_y |Φ_d⟩ = f(x, y)/d` (Eqs. (259), (273)). -/
lemma family_trace (k : ℕ) (x y : Ray 4) :
    (ObliviousRSP.maxEnt (Fin (4 + k)) * (aliceFam (4 + k) x 0 ⊗ₖ bobFam (4 + k) y 0)).trace =
      (((4 + k : ℕ) : ℂ))⁻¹ * (x.1 * y.1).trace := by
  rw [maxEnt_trace]
  congr 1
  simp only [aliceFam, bobFam, binMeas, if_true, embed4]
  have hrow : ∀ i : Fin (4 + k), ∑ k' : Fin (4 + k),
      (if h : (k' : ℕ) < 4 ∧ (i : ℕ) < 4 then (x.1.map star) ⟨k', h.1⟩ ⟨i, h.2⟩ else 0) *
        (if h : (k' : ℕ) < 4 ∧ (i : ℕ) < 4 then y.1 ⟨k', h.1⟩ ⟨i, h.2⟩ else 0) =
      if h : (i : ℕ) < 4 then ∑ j : Fin 4, (x.1.map star) j ⟨i, h⟩ * y.1 j ⟨i, h⟩ else 0 := by
    intro i
    by_cases hi : (i : ℕ) < 4
    · rw [dif_pos hi, ← sum_embed (fun j => (x.1.map star) j ⟨i, hi⟩ * y.1 j ⟨i, hi⟩)]
      refine Finset.sum_congr rfl (fun k' _ => ?_)
      by_cases hk : (k' : ℕ) < 4
      · rw [dif_pos ⟨hk, hi⟩, dif_pos ⟨hk, hi⟩, dif_pos hk]
      · rw [dif_neg (fun h => hk h.1), dif_neg hk, zero_mul]
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero (fun k' _ => ?_)
      rw [dif_neg (fun h => hi h.2), zero_mul]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), sum_embed
    (fun i => ∑ j : Fin 4, (x.1.map star) j i * y.1 j i)]
  simp only [Matrix.trace, Matrix.diag, mul_apply, Matrix.map_apply]
  have hx : ∀ i j : Fin 4, star (x.1 j i) = x.1 i j := by
    intro i j
    have := congrFun (congrFun x.2.1.eq i) j
    rwa [conjTranspose_apply] at this
  simp only [hx]

/-! ### The response functions of a family simulation -/

universe u

section main

variable {k dC : ℕ}
  (S : FamilyBellSim.{u} (4 + k) dC (ObliviousRSP.maxEnt (Fin (4 + k))) (aliceFam (4 + k))
    (bobFam (4 + k)))

/-- `A_{λ,c}(x) = p_A(0, c | x, λ)` (Eq. (261)). -/
def Afun (l : S.Λ) (c : Fin dC) (x : Ray 4) : ℝ := S.pA 0 c x l

/-- `B_{λ,c}(y) = p_B(0 | y, c, λ)` (Eq. (262)). -/
def Bfun (l : S.Λ) (c : Fin dC) (y : Ray 4) : ℝ := S.pB 0 y c l

lemma A_bounds (l : S.Λ) (c : Fin dC) (x : Ray 4) : 0 ≤ Afun S l c x ∧ Afun S l c x ≤ 1 := by
  refine ⟨S.pA_nonneg _ _ _ _, ?_⟩
  calc S.pA 0 c x l ≤ ∑ c', S.pA 0 c' x l :=
        Finset.single_le_sum (f := fun c' => S.pA 0 c' x l)
          (fun c' _ => S.pA_nonneg 0 c' x l) (Finset.mem_univ c)
    _ ≤ ∑ a, ∑ c', S.pA a c' x l :=
        Finset.single_le_sum (f := fun a => ∑ c', S.pA a c' x l)
          (fun a _ => Finset.sum_nonneg (fun c' _ => S.pA_nonneg a c' x l)) (Finset.mem_univ 0)
    _ = 1 := S.pA_sum _ _

lemma B_bounds (l : S.Λ) (c : Fin dC) (y : Ray 4) : 0 ≤ Bfun S l c y ∧ Bfun S l c y ≤ 1 := by
  refine ⟨S.pB_nonneg _ _ _ _, ?_⟩
  calc S.pB 0 y c l ≤ ∑ b, S.pB b y c l :=
        Finset.single_le_sum (f := fun b => S.pB b y c l)
          (fun b _ => S.pB_nonneg b y c l) (Finset.mem_univ 0)
    _ = 1 := S.pB_sum _ _ _

lemma A_meas_joint (c : Fin dC) : Measurable (fun q : Ray 4 × S.Λ => Afun S q.2 c q.1) :=
  S.pA_meas 0 c

lemma B_meas_joint (c : Fin dC) : Measurable (fun q : Ray 4 × S.Λ => Bfun S q.2 c q.1) :=
  S.pB_meas 0 c

lemma A_meas (l : S.Λ) (c : Fin dC) : Measurable (Afun S l c) :=
  (A_meas_joint S c).comp (measurable_id.prodMk measurable_const)

lemma B_meas (l : S.Λ) (c : Fin dC) : Measurable (Bfun S l c) :=
  (B_meas_joint S c).comp (measurable_id.prodMk measurable_const)

/-- Exact reproduction of `f(x, y)/d` (Eqs. (260), (273)). -/
lemma exact_ray (x y : Ray 4) :
    fid x y / ((4 + k : ℕ) : ℝ) = ∫ l, ∑ c, Afun S l c x * Bfun S l c y ∂S.μ := by
  show fid x y / ((4 + k : ℕ) : ℝ) = ∫ l, ∑ c, S.pA 0 c x l * S.pB 0 y c l ∂S.μ
  have h := S.exact x y 0 0
  rw [family_trace] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  unfold fid
  have : (((4 + k : ℕ) : ℂ))⁻¹ = (((((4 + k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- The joint integrand `(W, λ) ↦ A_{λ,c}(X(W)) B_{λ,c}(Y_t(W))`. -/
noncomputable def Fint (t : ℝ) (c : Fin dC) (q : unitaryGroup (Fin 4) ℂ × S.Λ) : ℝ :=
  Afun S q.2 c (Xray q.1) * Bfun S q.2 c (Yray t q.1)

lemma Fint_meas (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin dC) : Measurable (Fint S t c) := by
  have h1 : Measurable (fun q : unitaryGroup (Fin 4) ℂ × S.Λ => Afun S q.2 c (Xray q.1)) :=
    (A_meas_joint S c).comp ((Xray_cont.measurable.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun q : unitaryGroup (Fin 4) ℂ × S.Λ => Bfun S q.2 c (Yray t q.1)) :=
    (B_meas_joint S c).comp
      (((Yray_cont t ht0 ht1).measurable.comp measurable_fst).prodMk measurable_snd)
  exact h1.mul h2

lemma Fint_bounds (t : ℝ) (c : Fin dC) (q : unitaryGroup (Fin 4) ℂ × S.Λ) :
    0 ≤ Fint S t c q ∧ Fint S t c q ≤ 1 := by
  have h1 := A_bounds S q.2 c (Xray q.1)
  have h2 := B_bounds S q.2 c (Yray t q.1)
  unfold Fint
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩

/-- The fixed-fidelity averages `a_{λ,c}(t)` (Eq. (263)). -/
noncomputable def aval (t : ℝ) (l : S.Λ) (c : Fin dC) : ℝ := fidAvg (Afun S l c) (Bfun S l c) t

lemma aval_eq (t : ℝ) (l : S.Λ) (c : Fin dC) :
    aval S t l c = ∫ W, Fint S t c (W, l) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) := rfl

lemma Fint_integrable_W (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin dC) (l : S.Λ) :
    Integrable (fun W => Fint S t c (W, l)) (QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((Fint_meas S t ht0 ht1 c).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ (fun W => ?_))
  have := Fint_bounds S t c (W, l)
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

lemma aval_meas (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin dC) :
    Measurable (fun l => aval S t l c) := by
  have h : StronglyMeasurable (fun l : S.Λ =>
      ∫ W, Fint S t c (W, l) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4))) :=
    (Fint_meas S t ht0 ht1 c).stronglyMeasurable.integral_prod_left'
  exact h.measurable

lemma aval_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (l : S.Λ) (c : Fin dC) :
    0 ≤ aval S t l c ∧ aval S t l c ≤ 1 := by
  rw [aval_eq]
  refine ⟨integral_nonneg (fun W => (Fint_bounds S t c (W, l)).1), ?_⟩
  calc ∫ W, Fint S t c (W, l) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4))
      ≤ ∫ _W, (1 : ℝ) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) :=
        integral_mono (Fint_integrable_W S t ht0 ht1 c l) (integrable_const 1)
          (fun W => (Fint_bounds S t c (W, l)).2)
    _ = 1 := by simp

lemma aval_integrable (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin dC) :
    Integrable (fun l => aval S t l c) S.μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (aval_meas S t ht0 ht1 c).aestronglyMeasurable
    (ae_of_all _ (fun l => ?_))
  have := aval_bounds S t ht0 ht1 l c
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- Averaging over `η_t` (Eqs. (264), (274)): `t/d = Σ_c ∫ a_{λ,c}(t) dμ`. -/
lemma key (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / ((4 + k : ℕ) : ℝ) = ∑ c, ∫ l, aval S t l c ∂S.μ := by
  have hW : ∀ W : unitaryGroup (Fin 4) ℂ,
      t / ((4 + k : ℕ) : ℝ) = ∫ l, ∑ c, Fint S t c (W, l) ∂S.μ := by
    intro W
    have h := exact_ray S (Xray W) (Yray t W)
    rw [fid_XY t ht0 ht1 W] at h
    exact h
  have hint : Integrable (Function.uncurry fun (W : unitaryGroup (Fin 4) ℂ) (l : S.Λ) =>
      ∑ c, Fint S t c (W, l)) ((QAdvFew.PoQOracle.Supplement.haarU (Fin 4)).prod S.μ) := by
    refine Integrable.mono' (integrable_const (dC : ℝ)) ?_ (ae_of_all _ (fun q => ?_))
    · exact (Finset.measurable_sum _ (fun c _ => Fint_meas S t ht0 ht1 c)).aestronglyMeasurable
    · have h0 : 0 ≤ ∑ c, Fint S t c q := Finset.sum_nonneg (fun c _ => (Fint_bounds S t c q).1)
      show ‖∑ c, Fint S t c q‖ ≤ dC
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      calc ∑ c, Fint S t c q ≤ ∑ _c : Fin dC, (1 : ℝ) :=
            Finset.sum_le_sum (fun c _ => (Fint_bounds S t c q).2)
        _ = dC := by simp
  calc t / ((4 + k : ℕ) : ℝ) = ∫ _W, t / ((4 + k : ℕ) : ℝ) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) := by
        simp
    _ = ∫ W, ∫ l, ∑ c, Fint S t c (W, l) ∂S.μ ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) :=
        integral_congr_ae (ae_of_all _ hW)
    _ = ∫ l, ∫ W, ∑ c, Fint S t c (W, l) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) ∂S.μ :=
        integral_integral_swap hint
    _ = ∫ l, ∑ c, aval S t l c ∂S.μ := by
        refine integral_congr_ae (ae_of_all _ (fun l => ?_))
        simp only
        rw [integral_finsetSum _ (fun c _ => Fint_integrable_W S t ht0 ht1 c l)]
        rfl
    _ = ∑ c, ∫ l, aval S t l c ∂S.μ :=
        integral_finsetSum _ (fun c _ => aval_integrable S t ht0 ht1 c)

/-- No exact one-way simulation of the family on `|Φ_d⟩`, `d ≥ 4`, with finitely many messages
(proof of Theorem C.5, Eqs. (265)–(272), and of Corollary C.6, Eq. (274)). -/
theorem no_sim (S : FamilyBellSim.{u} (4 + k) dC (ObliviousRSP.maxEnt (Fin (4 + k)))
    (aliceFam (4 + k)) (bobFam (4 + k))) : False := by
  have hd : (0 : ℝ) < ((4 + k : ℕ) : ℝ) := by positivity
  have hzero := key S 0 le_rfl zero_le_one
  rw [zero_div] at hzero
  have hnonneg : ∀ c, 0 ≤ ∫ l, aval S 0 l c ∂S.μ :=
    fun c => integral_nonneg (fun l => (aval_bounds S 0 le_rfl zero_le_one l c).1)
  have hc0 : ∀ c, ∫ l, aval S 0 l c ∂S.μ = 0 := by
    intro c
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hnonneg c)).mp hzero.symm c
      (Finset.mem_univ c)
  have hae0 : ∀ᵐ l ∂S.μ, ∀ c, aval S 0 l c = 0 := by
    refine ae_all_iff.mpr (fun c => ?_)
    have h := (integral_eq_zero_iff_of_nonneg
      (fun l => (aval_bounds S 0 le_rfl zero_le_one l c).1)
      (aval_integrable S 0 le_rfl zero_le_one c)).mp (hc0 c)
    filter_upwards [h] with l hl
    exact hl
  have hB2 : ∀ᵐ l ∂S.μ, ∀ c,
      Tendsto (fun t => aval S t l c / t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ aval S t l c / t ∧ aval S t l c / t ≤ 8 := by
    filter_upwards [hae0] with l hl c
    exact lemma_B_2 (Afun S l c) (Bfun S l c) (A_meas S l c) (B_meas S l c) (A_bounds S l c)
      (B_bounds S l c) (hl c)
  have hev : Set.Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  have hlim : ∀ c, Tendsto (fun t => ∫ l, aval S t l c / t ∂S.μ) (𝓝[>] 0) (𝓝 0) := by
    intro c
    have h := tendsto_integral_filter_of_dominated_convergence (μ := S.μ) (l := 𝓝[>] (0 : ℝ))
      (F := fun t l => aval S t l c / t) (f := fun _ => (0 : ℝ)) (fun _ => (8 : ℝ)) ?_ ?_
      (integrable_const 8) ?_
    · simpa using h
    · filter_upwards [hev] with t ht
      exact ((aval_meas S t ht.1.le (by linarith [ht.2]) c).div_const t).aestronglyMeasurable
    · filter_upwards [hev] with t ht
      filter_upwards [hB2] with l hl
      have h8 := (hl c).2 t ht
      rw [Real.norm_eq_abs, abs_of_nonneg h8.1]
      exact h8.2
    · filter_upwards [hB2] with l hl
      exact (hl c).1
  have hsum : Tendsto (fun t => ∑ c, ∫ l, aval S t l c / t ∂S.μ) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin dC)) (fun c _ => hlim c)
    simpa using h
  have hone : (fun t => ∑ c, ∫ l, aval S t l c / t ∂S.μ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => 1 / ((4 + k : ℕ) : ℝ) := by
    filter_upwards [hev] with t ht
    have hk := key S t ht.1.le (by linarith [ht.2])
    simp only [integral_div]
    rw [← Finset.sum_div, ← hk]
    field_simp
    exact div_self ht.1.ne'
  have h1 : Tendsto (fun _ : ℝ => 1 / ((4 + k : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) := hsum.congr' hone
  have := tendsto_nhds_unique tendsto_const_nhds h1
  have hpos : 0 < 1 / ((4 + k : ℕ) : ℝ) := by positivity
  exact hpos.ne' this

end main

end ThmC5

open ThmC5

universe u

/-- **Corollary C.6** (higher-dimensional maximally entangled states; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 38). For every `d ≥ 4`, the binary projective family of Eq. (256), embedded
in `ℂ^d` with complementary effects taken with respect to `1_d`, on `|Φ_d⟩` admits no exact one-way
classical simulation with any finite message dimension. -/
theorem solution (d : ℕ) (hd : 4 ≤ d) (dC : ℕ) :
    IsEmpty (FamilyBellSim.{u} d dC (ObliviousRSP.maxEnt (Fin d)) (aliceFam d) (bobFam d)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 4 + k := ⟨d - 4, by omega⟩
  exact ⟨fun S => no_sim S⟩
