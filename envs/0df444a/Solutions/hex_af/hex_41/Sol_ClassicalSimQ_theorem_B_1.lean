-- Prove2me | solution 1 for ClassicalSimQ.theorem_B_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:38:16.423646+00:00
-- url     : https://prove2.me/submissions/51db99e3-df3a-4dbb-b30b-8e6130edb274
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_48.hex_99.Def_ClassicalSimQ_Ccl
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity
import Theorems.hex_ac.hex_45.Thm_ClassicalSimQ_lemma_B_2
import Theorems.hex_ef.hex_ab.Thm_ClassicalSimQ_remark_A_2

open ClassicalSimQ MeasureTheory Matrix Filter Topology
open scoped ComplexOrder

namespace ThmB1

/-! ### Rays as states and as binary measurements -/

lemma ray_psd {n : ℕ} (x : Ray n) : x.1.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self x.1
  rwa [x.2.1.eq, x.2.2.1] at h

lemma one_sub_ray_psd {n : ℕ} (x : Ray n) : (1 - x.1).PosSemidef := by
  have hH : (1 - x.1)ᴴ = 1 - x.1 := by rw [conjTranspose_sub, conjTranspose_one, x.2.1.eq]
  have hI : (1 - x.1)ᴴ * (1 - x.1) = 1 - x.1 := by
    rw [hH, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, x.2.2.1, sub_self,
      sub_zero]
  have h := posSemidef_conjTranspose_mul_self (1 - x.1)
  rwa [hI] at h

/-- The pure state `P_x` of a ray. -/
def rayState (x : Ray 4) : State 4 := ⟨x.1, ray_psd x, x.2.2.2⟩

/-- The binary measurement `{P_y, 1 − P_y}` of a ray. -/
def rayPOVM (y : Ray 4) : POVM 4 2 :=
  ⟨binMeas y.1, ⟨fun b => by
    fin_cases b
    · simpa [binMeas] using ray_psd y
    · simpa [binMeas] using one_sub_ray_psd y, by simp [binMeas, Fin.sum_univ_two]⟩⟩

lemma rayState_cont : Continuous rayState :=
  continuous_subtype_val.subtype_mk _

lemma rayPOVM_cont : Continuous rayPOVM := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro b
  by_cases hb : b = 0
  · simp only [binMeas, hb, if_true]
    exact continuous_subtype_val
  · simp only [binMeas, hb, if_false]
    exact continuous_const.sub continuous_subtype_val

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

/-! ### The response functions of a simulation, restricted to rays -/

universe u

section main

variable {dC : ℕ} (S : ClassicalSim.{u} 4 dC)

/-- `A_{λ,c}(x) = p_A(c | P_x, λ)` (Eq. (84)). -/
def Afun (l : S.Λ) (c : Fin dC) (x : Ray 4) : ℝ := S.pA c (rayState x) l

/-- `B_{λ,c}(y) = p_B(0 | M_y, c, λ)` (Eq. (85)). -/
def Bfun (l : S.Λ) (c : Fin dC) (y : Ray 4) : ℝ := S.pB 2 0 (rayPOVM y) c l

lemma A_bounds (l : S.Λ) (c : Fin dC) (x : Ray 4) : 0 ≤ Afun S l c x ∧ Afun S l c x ≤ 1 := by
  refine ⟨S.pA_nonneg _ _ _, ?_⟩
  calc S.pA c (rayState x) l ≤ ∑ c', S.pA c' (rayState x) l :=
        Finset.single_le_sum (f := fun c' => S.pA c' (rayState x) l)
          (fun c' _ => S.pA_nonneg c' _ l) (Finset.mem_univ c)
    _ = 1 := S.pA_sum _ _

lemma B_bounds (l : S.Λ) (c : Fin dC) (y : Ray 4) : 0 ≤ Bfun S l c y ∧ Bfun S l c y ≤ 1 := by
  refine ⟨S.pB_nonneg 2 (by norm_num) _ _ _ _, ?_⟩
  calc S.pB 2 0 (rayPOVM y) c l ≤ ∑ b, S.pB 2 b (rayPOVM y) c l :=
        Finset.single_le_sum (f := fun b => S.pB 2 b (rayPOVM y) c l)
          (fun b _ => S.pB_nonneg 2 (by norm_num) b _ c l) (Finset.mem_univ 0)
    _ = 1 := S.pB_sum 2 (by norm_num) _ _ _

lemma A_meas_joint (c : Fin dC) : Measurable (fun q : Ray 4 × S.Λ => Afun S q.2 c q.1) :=
  (S.pA_meas c).comp ((rayState_cont.measurable.comp measurable_fst).prodMk measurable_snd)

lemma B_meas_joint (c : Fin dC) : Measurable (fun q : Ray 4 × S.Λ => Bfun S q.2 c q.1) :=
  (S.pB_meas 2 (by norm_num) 0 c).comp
    ((rayPOVM_cont.measurable.comp measurable_fst).prodMk measurable_snd)

lemma A_meas (l : S.Λ) (c : Fin dC) : Measurable (Afun S l c) :=
  (A_meas_joint S c).comp (measurable_id.prodMk measurable_const)

lemma B_meas (l : S.Λ) (c : Fin dC) : Measurable (Bfun S l c) :=
  (B_meas_joint S c).comp (measurable_id.prodMk measurable_const)

/-- Exact reproduction of the fidelity (Eq. (86)). -/
lemma exact_ray (x y : Ray 4) : fid x y = ∫ l, ∑ c, Afun S l c x * Bfun S l c y ∂S.μ := by
  have h := S.exact 2 (by norm_num) (rayState x) (rayPOVM y) 0
  have hxy : (rayState x).1 * (rayPOVM y).1 0 = x.1 * y.1 := by
    simp [rayState, rayPOVM, binMeas]
  rw [hxy] at h
  unfold fid
  rw [h, Complex.ofReal_re]
  rfl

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

/-- The fixed-fidelity averages `a_{λ,c}(t)` (Eq. (89)). -/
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

/-- Averaging the exact reproduction over `η_t` (Eqs. (87)–(90)): `t = Σ_c ∫ a_{λ,c}(t) dμ`. -/
lemma key (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t = ∑ c, ∫ l, aval S t l c ∂S.μ := by
  have hW : ∀ W : unitaryGroup (Fin 4) ℂ, t = ∫ l, ∑ c, Fint S t c (W, l) ∂S.μ := by
    intro W
    exact (fid_XY t ht0 ht1 W).symm.trans (exact_ray S (Xray W) (Yray t W))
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
  calc t = ∫ _W, t ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) := by simp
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

/-- No exact classical simulation of ququart communication with a finite message alphabet
(proof of Theorem B.1, Eqs. (91)–(98)). -/
theorem no_sim (S : ClassicalSim.{u} 4 dC) : False := by
  -- `a_{λ,c}(0) = 0` for `μ`-a.e. `λ`
  have hzero := key S 0 le_rfl zero_le_one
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
  -- the zero-slope lemma for almost every `λ`
  have hB2 : ∀ᵐ l ∂S.μ, ∀ c,
      Tendsto (fun t => aval S t l c / t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ aval S t l c / t ∧ aval S t l c / t ≤ 8 := by
    filter_upwards [hae0] with l hl c
    exact lemma_B_2 (Afun S l c) (Bfun S l c) (A_meas S l c) (B_meas S l c) (A_bounds S l c)
      (B_bounds S l c) (hl c)
  have hev : Set.Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  -- dominated convergence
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
  have hone : (fun t => ∑ c, ∫ l, aval S t l c / t ∂S.μ) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hev] with t ht
    have hk := key S t ht.1.le (by linarith [ht.2])
    simp only [integral_div]
    rw [← Finset.sum_div, ← hk, div_self ht.1.ne']
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := hsum.congr' hone
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end main

end ThmB1

open ThmB1

universe u

/-- **Theorem B.1** (no finite classical simulation for `d_Q ≥ 4`; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 16, Eqs. (67)–(68)). The exact classical communication cost of ququart
communication is infinite, `C_cl(4) = ∞`, and consequently `C_cl(d_Q) = ∞` for every `d_Q ≥ 4`:
no probability space of shared randomness (in any universe), no finite message dimension and no
measurable encoder/decoders reproduce `tr(ρ M_b)` for all states and all finite-outcome POVMs. -/
theorem solution : Ccl.{u} 4 = ⊤ ∧ ∀ dQ : ℕ, 4 ≤ dQ → Ccl.{u} dQ = ⊤ := by
  have hempty : ∀ dQ : ℕ, 4 ≤ dQ → {x : ℕ∞ | ∃ dC : ℕ, (dC : ℕ∞) = x ∧ Sim.{u} dQ dC} = ∅ := by
    intro dQ hdQ
    ext x
    constructor
    · rintro ⟨dC, _, hS⟩
      obtain ⟨S⟩ := (remark_A_2.{u}).2 4 dQ dC hdQ hS
      exact (no_sim S).elim
    · intro h
      exact h.elim
  refine ⟨?_, fun dQ hdQ => ?_⟩
  · unfold Ccl
    rw [hempty 4 le_rfl, sInf_empty]
  · unfold Ccl
    rw [hempty dQ hdQ, sInf_empty]
