-- Prove2me | solution 1 for SFTvsICL.theorem_c_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:59.215684+00:00
-- url     : https://prove2.me/submissions/1475c6bd-8e8f-45e9-9ad3-35e56292247f

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C1

/-- `F` is square integrable with mean `m` and variance `v`. -/
def HasMV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) (m v : ℝ) : Prop :=
  MemLp F 2 μ ∧ μ[F] = m ∧ Var[F; μ] = v

lemma integral_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

lemma HasMV.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ} {g : β → ℝ}
    {m1 v1 m2 v2 : ℝ} (hf : HasMV μ f m1 v1) (hg : HasMV ν g m2 v2) :
    HasMV (μ.prod ν) (fun p => f p.1 + g p.2) (m1 + m2) (v1 + v2) := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have F1 : MemLp (fun p : α × β => f p.1) 2 (μ.prod ν) :=
    hf1.comp_measurePreserving measurePreserving_fst
  have G1 : MemLp (fun p : α × β => g p.2) 2 (μ.prod ν) :=
    hg1.comp_measurePreserving measurePreserving_snd
  refine ⟨F1.add G1, ?_, ?_⟩
  · rw [integral_add (F1.integrable one_le_two) (G1.integrable one_le_two), integral_fun_fst,
      integral_fun_snd]
    simp [hf2, hg2]
  · have hind : IndepFun (fun p : α × β => f p.1) (fun p => g p.2) (μ.prod ν) :=
      indepFun_prod₀ hf1.aestronglyMeasurable.aemeasurable hg1.aestronglyMeasurable.aemeasurable
    rw [hind.variance_fun_add F1 G1,
      measurePreserving_fst.variance_fun_comp hf1.aestronglyMeasurable.aemeasurable,
      measurePreserving_snd.variance_fun_comp hg1.aestronglyMeasurable.aemeasurable, hf3, hg3]

lemma HasMV.pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] {μ : ι → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ι → α → ℝ} {m v : ι → ℝ}
    (h : ∀ i, HasMV (μ i) (f i) (m i) (v i)) :
    HasMV (Measure.pi μ) (fun x => ∑ i, f i (x i)) (∑ i, m i) (∑ i, v i) := by
  have F : ∀ i, MemLp (fun x : ι → α => f i (x i)) 2 (Measure.pi μ) := fun i =>
    (h i).1.comp_measurePreserving (measurePreserving_eval _ i)
  have hfun : (fun x : ι → α => ∑ i, f i (x i)) = ∑ i, fun x : ι → α => f i (x i) := by
    funext x; simp [Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact memLp_finsetSum' _ (fun i _ => F i)
  · rw [integral_finsetSum _ (fun i _ => (F i).integrable one_le_two)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mp (measurePreserving_eval _ i) (h i).1.aestronglyMeasurable]
    exact (h i).2.1
  · rw [hfun, variance_sum_pi (fun i => (h i).1)]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2

lemma hasMV_gaussianReal (v : ℝ≥0) (b : ℝ) :
    HasMV (gaussianReal 0 v) (fun e => b * e) 0 (b ^ 2 * v) := by
  refine ⟨(memLp_id_gaussianReal 2).const_mul b, ?_, ?_⟩
  · rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · rw [variance_const_mul]
    have h2 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    rw [show (fun e : ℝ => e) = id from rfl, h2]

lemma hasMV_mvGaussian {d : ℕ} (μ : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (a : Fin d → ℝ) :
    HasMV (multivariateGaussian μ S) (fun θ => ∑ i, a i * θ i) (∑ i, a i * μ i)
      (a ⬝ᵥ S *ᵥ a) := by
  have hfun : (fun θ : Vec d => ∑ i, a i * θ i) = fun θ => inner ℝ (WithLp.toLp 2 a) θ := by
    funext θ; simp [PiLp.inner_apply, mul_comm]
  rw [hfun]
  refine ⟨(IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).const_inner (𝕜 := ℝ)
    (WithLp.toLp 2 a), ?_, ?_⟩
  · have := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
      (WithLp.toLp 2 a)
    simp only [id] at this
    beta_reduce
    rw [this, integral_id_multivariateGaussian]
    simp [PiLp.inner_apply, mul_comm]
  · rw [← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]

lemma HasMV.congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {m v : ℝ}
    (h : HasMV μ F m v) (hFG : ∀ x, F x = G x) : HasMV μ G m v := by
  have : F = G := funext hFG
  rwa [← this]

lemma HasMV.of_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {m v m' v' : ℝ}
    (h : HasMV μ F m v) (hm : m = m') (hv : v = v') : HasMV μ F m' v' := hm ▸ hv ▸ h

lemma HasMV.integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {m v : ℝ} (h : HasMV μ F m v) : ∫ x, F x ^ 2 ∂μ = v + m ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := variance_eq_sub h1
  rw [h3, h2] at this
  have e : ∫ x, F x ^ 2 ∂μ = μ[F ^ 2] := rfl
  rw [e]; linarith

/-- The error of a linear estimator `B Y + C Ỹ` in the model of Section 2.1. -/
theorem mse_linear {N Nt d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (Xt : Matrix (Fin Nt) (Fin d) ℝ)
    (μθ : Vec d) (Sth Sstar Sa : Matrix (Fin d) (Fin d) ℝ) (sig sigt c : ℝ)
    (hSth : Sth.PosSemidef) (hSstar : Sstar.PosSemidef) (hSa : Sa.PosSemidef)
    (h32 : Assumption32 X Sth c)
    (B : Matrix (Fin d) (Fin N) ℝ) (C : Matrix (Fin d) (Fin Nt) ℝ) :
    mse (sampleLaw N Nt μθ Sth sig Sstar sigt Sa)
        (fun w => B *ᵥ pretrainY X w + C *ᵥ personalY Xt w) =
      ENNReal.ofReal (∑ j, (((B * X) *ᵥ (fun k => μθ k)) j ^ 2 +
        (c ^ 2 + sig ^ 2) * ∑ n, B j n ^ 2 +
        (((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j ⬝ᵥ Sstar *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j) + sigt ^ 2 * ∑ k, C j k ^ 2 + Sa j j)) := by
  set law := sampleLaw N Nt μθ Sth sig Sstar sigt Sa
  have hlaw : IsProbabilityMeasure law := by
    simp only [law, sampleLaw]; infer_instance
  -- the five independent pieces of the `j`-th error coordinate
  have key : ∀ j : Fin d, HasMV law
      (fun w => w.2.2.1 j - ((B *ᵥ pretrainY X w + C *ᵥ personalY Xt w) j + w.2.2.2.2 j))
      (-((B * X) *ᵥ (fun k => μθ k)) j)
      ((c ^ 2 + sig ^ 2) * ∑ n, B j n ^ 2 +
        (((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j ⬝ᵥ Sstar *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j) + sigt ^ 2 * ∑ k, C j k ^ 2 + Sa j j) := by
    intro j
    have h1 := HasMV.pi (μ := fun _ : Fin N => multivariateGaussian μθ Sth)
      (fun n => hasMV_mvGaussian μθ Sth hSth (fun k => -(B j n) * X n k))
    have h2 := HasMV.pi (μ := fun _ : Fin N => gaussianReal 0 (sig ^ 2).toNNReal)
      (fun n => hasMV_gaussianReal (sig ^ 2).toNNReal (-(B j n)))
    have h3 := hasMV_mvGaussian 0 Sstar hSstar (((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j)
    have h4 := HasMV.pi (μ := fun _ : Fin Nt => gaussianReal 0 (sigt ^ 2).toNNReal)
      (fun k => hasMV_gaussianReal (sigt ^ 2).toNNReal (-(C j k)))
    have h5 := hasMV_mvGaussian 0 Sa hSa (fun k => -((Pi.single j (1 : ℝ) : Fin d → ℝ) k))
    have hall := h1.prod (h2.prod (h3.prod (h4.prod h5)))
    refine HasMV.of_eq (hall.congr ?_) ?_ ?_
    · intro w
      have e1 : ∑ n, ∑ k, -B j n * X n k * (w.1 n) k = -∑ n, B j n * ∑ k, X n k * (w.1 n) k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have e2 : (B *ᵥ pretrainY X w) j =
          ∑ n, B j n * ∑ k, X n k * (w.1 n) k + ∑ n, B j n * w.2.1 n := by
        simp only [mulVec, dotProduct, pretrainY, mul_add, Finset.sum_add_distrib]
      have e3 : ∑ k, ((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) j k * w.2.2.1 k =
          w.2.2.1 j - ((C * Xt) *ᵥ (fun k => w.2.2.1 k)) j := by
        change (((1 : Matrix (Fin d) (Fin d) ℝ) - C * Xt) *ᵥ (fun k => w.2.2.1 k)) j = _
        rw [sub_mulVec, one_mulVec]; rfl
      have e4 : (C *ᵥ personalY Xt w) j =
          ((C * Xt) *ᵥ (fun k => w.2.2.1 k)) j + ∑ k, C j k * w.2.2.2.1 k := by
        rw [personalY, mulVec_add, mulVec_mulVec]; rfl
      have e5 : ∑ k, -((Pi.single j (1 : ℝ) : Fin d → ℝ) k) * w.2.2.2.2 k = -w.2.2.2.2 j := by
        simp [Pi.single_apply]
      simp only [Pi.add_apply]
      rw [e1, e2, e3, e4, e5]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    · simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
    · have ea : ∀ n, ((fun k => -B j n * X n k) ⬝ᵥ Sth *ᵥ fun k => -B j n * X n k) =
          B j n ^ 2 * c ^ 2 := by
        intro n
        have : (fun k => -B j n * X n k) = (-B j n) • X n := by
          funext k; simp [smul_eq_mul]
        rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, h32 n]
        simp [smul_eq_mul]; ring
      have eb : ((fun k => -((Pi.single j (1 : ℝ) : Fin d → ℝ) k)) ⬝ᵥ
          Sa *ᵥ fun k => -((Pi.single j (1 : ℝ) : Fin d → ℝ) k)) = Sa j j := by
        have : (fun k => -((Pi.single j (1 : ℝ) : Fin d → ℝ) k)) = -(Pi.single j (1 : ℝ)) := rfl
        rw [this, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
        simp [dotProduct, mulVec, Pi.single_apply]
      simp only [ea, eb, Real.coe_toNNReal _ (sq_nonneg _), neg_sq]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
  have hint : ∀ j : Fin d, Integrable (fun w : Sample N Nt d =>
      (w.2.2.1 j - ((B *ᵥ pretrainY X w + C *ᵥ personalY Xt w) j + w.2.2.2.2 j)) ^ 2) law :=
    fun j => (key j).1.integrable_sq
  unfold mse
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ fun j _ => hint j)
    (Filter.Eventually.of_forall fun w => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  congr 1
  rw [integral_finset_sum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(key j).integral_sq]
  ring

end C1

end SFTvsICL


namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C1

/-! ### Moore–Penrose uniqueness -/

lemma isPinv_unique {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {B B' : Matrix n m ℝ}
    (hB : IsPinv A B) (hB' : IsPinv A B') : B = B' := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  obtain ⟨k1, k2, k3, k4⟩ := hB'
  have eB : B = B * A * B' := by
    calc B = B * (A * B) := by rw [← Matrix.mul_assoc, h2]
      _ = B * (A * B)ᵀ := by rw [h3]
      _ = B * Bᵀ * Aᵀ := by rw [transpose_mul, Matrix.mul_assoc]
      _ = B * Bᵀ * (A * B' * A)ᵀ := by rw [k1]
      _ = B * (A * B)ᵀ * (A * B')ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = B * (A * B) * (A * B') := by rw [h3, k3]
      _ = B * A * B' := by
          rw [← Matrix.mul_assoc B A B, h2, Matrix.mul_assoc]
  have eB' : B' = B * A * B' := by
    calc B' = (B' * A) * B' := by rw [k2]
      _ = (B' * A)ᵀ * B' := by rw [k4]
      _ = Aᵀ * B'ᵀ * B' := by rw [transpose_mul]
      _ = (A * B * A)ᵀ * B'ᵀ * B' := by rw [h1]
      _ = (B * A)ᵀ * (B' * A)ᵀ * B' := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (B * A) * (B' * A) * B' := by rw [h4, k4]
      _ = B * A * B' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, k2, ← Matrix.mul_assoc]
  rw [eB, ← eB']

lemma pinv_eq {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {B : Matrix n m ℝ}
    (hB : IsPinv A B) : pinv A = B := by
  have h : ∃ B, IsPinv A B := ⟨B, hB⟩
  rw [pinv, dif_pos h]
  exact isPinv_unique h.choose_spec hB

/-! ### Matrices diagonal in the basis `V` -/

variable {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}

/-- `V diag(f) Vᵀ`. -/
def Vd (V : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  V * diagonal f * Vᵀ

lemma Vd_mul (hV : Vᵀ * V = 1) (f g : Fin d → ℝ) : Vd V f * Vd V g = Vd V (fun i => f i * g i) := by
  unfold Vd
  rw [show V * diagonal f * Vᵀ * (V * diagonal g * Vᵀ) =
      V * diagonal f * (Vᵀ * V) * diagonal g * Vᵀ by simp only [Matrix.mul_assoc]]
  rw [hV, Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]

lemma Vd_add (f g : Fin d → ℝ) : Vd V f + Vd V g = Vd V (fun i => f i + g i) := by
  unfold Vd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma Vd_sub (f g : Fin d → ℝ) : Vd V f - Vd V g = Vd V (fun i => f i - g i) := by
  unfold Vd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j; by_cases h : i = j <;> simp [diagonal, h]

lemma Vd_smul (a : ℝ) (f : Fin d → ℝ) : a • Vd V f = Vd V (fun i => a * f i) := by
  unfold Vd
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j; by_cases h : i = j <;> simp [diagonal, h]

lemma Vd_one (hV' : V * Vᵀ = 1) : Vd V (fun _ => 1) = 1 := by
  unfold Vd
  rw [show (diagonal fun _ : Fin d => (1 : ℝ)) = 1 from rfl, Matrix.mul_one, hV']

lemma Vd_transpose (f : Fin d → ℝ) : (Vd V f)ᵀ = Vd V f := by
  unfold Vd
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

lemma trace_Vd (hV : Vᵀ * V = 1) (f : Fin d → ℝ) : trace (Vd V f) = ∑ i, f i := by
  unfold Vd
  rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]

lemma Vd_isPinv (hV : Vᵀ * V = 1) (f : Fin d → ℝ) : IsPinv (Vd V f) (Vd V (fun i => (f i)⁻¹)) := by
  have e1 : ∀ x : ℝ, x * x⁻¹ * x = x := by
    intro x; by_cases hx : x = 0
    · simp [hx]
    · rw [mul_inv_cancel₀ hx, one_mul]
  have e2 : ∀ x : ℝ, x⁻¹ * x * x⁻¹ = x⁻¹ := by
    intro x; by_cases hx : x = 0
    · simp [hx]
    · rw [inv_mul_cancel₀ hx, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Vd_mul hV, Vd_mul hV]; simp only [e1]
  · rw [Vd_mul hV, Vd_mul hV]; simp only [e2]
  · rw [Vd_mul hV]; exact Vd_transpose _
  · rw [Vd_mul hV]; exact Vd_transpose _

lemma pinv_Vd (hV : Vᵀ * V = 1) (f : Fin d → ℝ) : pinv (Vd V f) = Vd V (fun i => (f i)⁻¹) :=
  pinv_eq (Vd_isPinv hV f)

lemma inv_Vd (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (f : Fin d → ℝ) (hf : ∀ i, f i ≠ 0) :
    (Vd V f)⁻¹ = Vd V (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Vd_mul hV, ← Vd_one hV']
  congr 1; funext i; exact mul_inv_cancel₀ (hf i)

lemma Vd_posSemidef (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) : (Vd V f).PosSemidef := by
  unfold Vd
  have : (diagonal f).PosSemidef := Matrix.PosSemidef.diagonal hf
  have h := this.mul_mul_conjTranspose_same V
  simpa [conjTranspose_eq_transpose_of_trivial] using h

lemma vdot_eq (μθ : Vec d) (i : Fin d) : vdot V μθ i = (Vᵀ *ᵥ (fun k => μθ k)) i := by
  simp [vdot, mulVec, dotProduct, transpose_apply]

lemma normsq_Vd (hV : Vᵀ * V = 1) (f : Fin d → ℝ) (μθ : Vec d) :
    ∑ j, (Vd V f *ᵥ (fun k => μθ k)) j ^ 2 = ∑ i, f i ^ 2 * vdot V μθ i ^ 2 := by
  set x := Vᵀ *ᵥ (fun k => μθ k)
  have hx : Vd V f *ᵥ (fun k => μθ k) = V *ᵥ (fun i => f i * x i) := by
    unfold Vd
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    congr 1; funext i; exact mulVec_diagonal _ _ _
  rw [hx]
  have key : ∀ y : Fin d → ℝ, ∑ j, (V *ᵥ y) j ^ 2 = ∑ i, y i ^ 2 := by
    intro y
    have : ∑ j, (V *ᵥ y) j ^ 2 = (V *ᵥ y) ⬝ᵥ (V *ᵥ y) := by
      simp [dotProduct, sq]
    rw [this, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
    simp [dotProduct, sq]
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vdot_eq]; ring

end C1

end SFTvsICL


namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C1

lemma sum_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    ∑ j, ∑ k, B j k ^ 2 = trace (B * Bᵀ) := by
  simp [trace, mul_apply, sq]

lemma sum_quad_eq_trace {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ)
    (S : Matrix n n ℝ) : ∑ j, R j ⬝ᵥ S *ᵥ R j = trace (R * S * Rᵀ) := by
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `mse_linear` in trace form. -/
theorem mse_linear' {N Nt d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (Xt : Matrix (Fin Nt) (Fin d) ℝ)
    (μθ : Vec d) (Sth Sstar Sa : Matrix (Fin d) (Fin d) ℝ) (sig sigt c : ℝ)
    (hSth : Sth.PosSemidef) (hSstar : Sstar.PosSemidef) (hSa : Sa.PosSemidef)
    (h32 : Assumption32 X Sth c)
    (B : Matrix (Fin d) (Fin N) ℝ) (C : Matrix (Fin d) (Fin Nt) ℝ)
    (est : Sample N Nt d → Fin d → ℝ)
    (hest : ∀ w, est w = B *ᵥ pretrainY X w + C *ᵥ personalY Xt w) :
    mse (sampleLaw N Nt μθ Sth sig Sstar sigt Sa) est =
      ENNReal.ofReal (∑ j, ((B * X) *ᵥ (fun k => μθ k)) j ^ 2 +
        (c ^ 2 + sig ^ 2) * trace (B * Bᵀ) +
        trace ((1 - C * Xt) * Sstar * (1 - C * Xt)ᵀ) + sigt ^ 2 * trace (C * Cᵀ) +
        trace Sa) := by
  have : est = fun w => B *ᵥ pretrainY X w + C *ᵥ personalY Xt w := funext hest
  rw [this, mse_linear X Xt μθ Sth Sstar Sa sig sigt c hSth hSstar hSa h32 B C]
  congr 1
  rw [← sum_sq_eq_trace, ← sum_sq_eq_trace, ← sum_quad_eq_trace]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma orth_facts {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V ∈ orthogonalGroup (Fin d) ℝ) :
    Vᵀ * V = 1 ∧ V * Vᵀ = 1 := by
  have h1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hV
  have h2 := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hV
  exact ⟨h1, h2⟩

lemma omega_eq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (Sth : Matrix (Fin d) (Fin d) ℝ)
    (sig c : ℝ) (h32 : Assumption32 X Sth c) :
    omegaMat X Sth sig = (sig ^ 2 + c ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  unfold omegaMat
  ext i j
  by_cases h : i = j
  · subst h; simp [h32 i]
  · simp [h, diagonal, one_apply]

lemma sigmaPre_eq {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (Sth V : Matrix (Fin d) (Fin d) ℝ)
    (sig c : ℝ) (pv : Fin d → ℝ) (h32 : Assumption32 X Sth c) (hV : Vᵀ * V = 1)
    (hXX : Xᵀ * X = Vd V (padSpec r pv)) :
    sigmaPre X Sth sig = Vd V (fun i => (sig ^ 2 + c ^ 2) * (padSpec r pv i)⁻¹) := by
  unfold sigmaPre
  rw [omega_eq X Sth sig c h32]
  have : pinv (Xᵀ * X) * Xᵀ * ((sig ^ 2 + c ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * X *
      pinv (Xᵀ * X) = (sig ^ 2 + c ^ 2) • (pinv (Xᵀ * X) * (Xᵀ * X) * pinv (Xᵀ * X)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [this, hXX, pinv_Vd hV, Vd_mul hV, Vd_mul hV, Vd_smul]
  congr 1; funext i
  by_cases h : padSpec r pv i = 0
  · simp [h]
  · field_simp

lemma padSpec_nonneg {d r : ℕ} {pv : Fin d → ℝ} (hpv : ∀ i : Fin d, (i : ℕ) < r → 0 < pv i)
    (i : Fin d) : 0 ≤ padSpec r pv i := by
  unfold padSpec; split_ifs with h
  · exact (hpv i h).le
  · exact le_rfl

theorem part_pre {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τ : Fin d → ℝ) (hSth : Sth.PosSemidef)
    (h31 : Assumption31 X Xt Sstar V r pv s τ) (h32 : Assumption32 X Sth c) :
    errPre Nt X μθ Sth sig Sstar sigt =
        ENNReal.ofReal (∑ i, τ i + ∑ i : Fin d, if (i : ℕ) < r then
          vdot V μθ i ^ 2 + (sig ^ 2 + c ^ 2) / pv i + (sig ^ 2 + c ^ 2) / pv i else 0) := by
  obtain ⟨hVo, hrd, hXX, hXtXt, hSs, hpv, hs, hτ⟩ := h31
  obtain ⟨hV, hV'⟩ := orth_facts hVo
  set D := padSpec r pv with hDdef
  have hXX' : Xᵀ * X = Vd V D := hXX
  have hSs' : Sstar = Vd V τ := hSs
  have hD : ∀ i, 0 ≤ D i := padSpec_nonneg hpv
  have hSig := sigmaPre_eq X Sth V sig c pv h32 hV hXX'
  have hSstarP : Sstar.PosSemidef := hSs' ▸ Vd_posSemidef τ hτ
  have hSigP : (sigmaPre X Sth sig).PosSemidef := by
    rw [hSig]; exact Vd_posSemidef _ fun i => mul_nonneg (by positivity) (inv_nonneg.2 (hD i))
  set P := pinv (Xᵀ * X) with hP
  have hPV : P = Vd V (fun i => (D i)⁻¹) := by rw [hP, hXX', pinv_Vd hV]
  unfold errPre
  rw [mse_linear' X Xt μθ Sth Sstar (sigmaPre X Sth sig) sig sigt c hSth hSstarP hSigP h32
    (P * Xᵀ) 0 _ (fun w => by simp [thetaPre, mulVec_mulVec, hP])]
  have e1 : P * Xᵀ * X = Vd V (fun i => (D i)⁻¹ * D i) := by
    rw [Matrix.mul_assoc, hXX', hPV, Vd_mul hV]
  have e2 : P * Xᵀ * (P * Xᵀ)ᵀ = Vd V (fun i => (D i)⁻¹) := by
    rw [transpose_mul, transpose_transpose,
      show P * Xᵀ * (X * Pᵀ) = P * (Xᵀ * X) * Pᵀ by simp only [Matrix.mul_assoc]]
    rw [hXX', hPV, Vd_transpose, Vd_mul hV, Vd_mul hV]
    congr 1; funext i
    by_cases h : D i = 0
    · simp [h]
    · field_simp
  rw [e1, e2, normsq_Vd hV, trace_Vd hV, hSig, trace_Vd hV]
  simp only [Matrix.zero_mul, sub_zero, Matrix.one_mul, transpose_one, Matrix.mul_one,
    transpose_zero, trace_zero, mul_zero, add_zero]
  rw [hSs', trace_Vd hV]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hDdef, padSpec]
  split_ifs with h
  · have := hpv i h
    field_simp
    ring
  · simp

end C1

end SFTvsICL


namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C1

lemma Vd_one_sub {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV' : V * Vᵀ = 1) (f : Fin d → ℝ) :
    1 - Vd V f = Vd V (fun i => 1 - f i) := by
  rw [← Vd_one hV', Vd_sub]

theorem part_icl {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τ : Fin d → ℝ) (hSth : Sth.PosSemidef) (hsigt : 0 < sigt)
    (h31 : Assumption31 X Xt Sstar V r pv s τ) (h32 : Assumption32 X Sth c) :
    errICL X Xt μθ Sth sig Sstar sigt =
        ENNReal.ofReal (∑ i : Fin d, if (i : ℕ) < r then
          (sigt ^ 2 * pv i / ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i)) ^ 2 *
              (τ i + vdot V μθ i ^ 2 + (sig ^ 2 + c ^ 2) / pv i) +
            sigt ^ 2 * (sig ^ 2 + c ^ 2) ^ 2 * s i /
              ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i) ^ 2 +
            sigt ^ 2 * (sig ^ 2 + c ^ 2) / ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i)
          else τ i) := by
  obtain ⟨hVo, hrd, hXX, hXtXt, hSs, hpv, hs, hτ⟩ := h31
  obtain ⟨hV, hV'⟩ := orth_facts hVo
  set D := padSpec r pv with hDdef
  set sb := sig ^ 2 + c ^ 2 with hsb
  have hsb0 : 0 ≤ sb := by positivity
  have hXX' : Xᵀ * X = Vd V D := hXX
  have hXtXt' : Xtᵀ * Xt = Vd V s := hXtXt
  have hSs' : Sstar = Vd V τ := hSs
  have hD : ∀ i, 0 ≤ D i := padSpec_nonneg hpv
  set e : Fin d → ℝ := fun i => sb * (D i)⁻¹ with he
  have he0 : ∀ i, 0 ≤ e i := fun i => mul_nonneg hsb0 (inv_nonneg.2 (hD i))
  set Sg := sigmaPre X Sth sig with hSg
  have hSig : Sg = Vd V e := sigmaPre_eq X Sth V sig c pv h32 hV hXX'
  have hSstarP : Sstar.PosSemidef := hSs' ▸ Vd_posSemidef τ hτ
  have hSigP : Sg.PosSemidef := by rw [hSig]; exact Vd_posSemidef _ he0
  set M := Xt * Sg * Xtᵀ + sigt ^ 2 • (1 : Matrix (Fin Nt) (Fin Nt) ℝ) with hM
  have hMpd : M.PosDef := by
    have h1 : (Xt * Sg * Xtᵀ).PosSemidef := by
      have := hSigP.mul_mul_conjTranspose_same Xt
      simpa [conjTranspose_eq_transpose_of_trivial] using this
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul (by positivity))
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hMpd.isUnit)
  set w : Fin d → ℝ := fun i => s i * e i + sigt ^ 2 with hw
  have hw0 : ∀ i, 0 < w i := fun i => by
    have := mul_nonneg (hs i) (he0 i); simp only [hw]; positivity
  have hWinv : Vd V (fun i => (w i)⁻¹) * Vd V w = 1 := by
    rw [Vd_mul hV, ← Vd_one hV']; congr 1; funext i; exact inv_mul_cancel₀ (hw0 i).ne'
  have hWX : Vd V w * Xtᵀ = Xtᵀ * M := by
    have : Vd V w = Xtᵀ * Xt * Sg + sigt ^ 2 • 1 := by
      rw [hXtXt', hSig, Vd_mul hV, ← Vd_one hV', Vd_smul, Vd_add]
      congr 1; funext i; simp [hw]
    rw [this, hM, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hpush : Xtᵀ * M⁻¹ = Vd V (fun i => (w i)⁻¹) * Xtᵀ := by
    calc Xtᵀ * M⁻¹ = Vd V (fun i => (w i)⁻¹) * (Vd V w * Xtᵀ) * M⁻¹ := by
          rw [← Matrix.mul_assoc, hWinv, Matrix.one_mul]
      _ = Vd V (fun i => (w i)⁻¹) * Xtᵀ := by
          rw [hWX, Matrix.mul_assoc, Matrix.mul_assoc, hMinv, Matrix.mul_one]
  set K := Sg * Xtᵀ * M⁻¹ with hK
  have hK' : K = Vd V (fun i => e i * (w i)⁻¹) * Xtᵀ := by
    rw [hK, Matrix.mul_assoc, hpush, ← Matrix.mul_assoc, hSig, Vd_mul hV]
  set k : Fin d → ℝ := fun i => e i * (w i)⁻¹ * s i with hk
  have hKX : K * Xt = Vd V k := by
    rw [hK', Matrix.mul_assoc, hXtXt', Vd_mul hV]
  have hKK : K * Kᵀ = Vd V (fun i => e i * (w i)⁻¹ * s i * (e i * (w i)⁻¹)) := by
    rw [hK', transpose_mul, transpose_transpose, Vd_transpose,
      show Vd V (fun i => e i * (w i)⁻¹) * Xtᵀ * (Xt * Vd V (fun i => e i * (w i)⁻¹)) =
        Vd V (fun i => e i * (w i)⁻¹) * (Xtᵀ * Xt) * Vd V (fun i => e i * (w i)⁻¹) by
        simp only [Matrix.mul_assoc]]
    rw [hXtXt', Vd_mul hV, Vd_mul hV]
  have hSICL : sigmaICL Xt Sg sigt = Vd V (fun i => e i - k i * e i) := by
    unfold sigmaICL
    rw [← hM, show Sg - Sg * Xtᵀ * M⁻¹ * Xt * Sg = Sg - K * Xt * Sg by rw [hK]]
    rw [hKX, hSig, Vd_mul hV, Vd_sub]
  have hSICLP : (sigmaICL Xt Sg sigt).PosSemidef := by
    rw [hSICL]
    refine Vd_posSemidef _ fun i => ?_
    have hk1 : k i ≤ 1 := by
      simp only [hk]
      rw [mul_assoc, mul_comm ((w i)⁻¹), ← mul_assoc, ← div_eq_mul_inv, div_le_one (hw0 i)]
      simp [hw]; nlinarith [hsigt]
    nlinarith [he0 i]
  set P := pinv (Xᵀ * X) with hP
  have hPV : P = Vd V (fun i => (D i)⁻¹) := by rw [hP, hXX', pinv_Vd hV]
  unfold errICL
  rw [← hSg]
  rw [mse_linear' X Xt μθ Sth Sstar (sigmaICL Xt Sg sigt) sig sigt c hSth hSstarP hSICLP h32
    ((1 - K * Xt) * (P * Xᵀ)) K _ (fun w' => by
      simp only [thetaICL, thetaPre, ← hM, ← hK, ← hP]
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]
      abel)]
  have hR : 1 - K * Xt = Vd V (fun i => 1 - k i) := by rw [hKX, Vd_one_sub hV']
  have e1 : (1 - K * Xt) * (P * Xᵀ) * X = Vd V (fun i => (1 - k i) * ((D i)⁻¹ * D i)) := by
    rw [hR, hPV, Matrix.mul_assoc, Matrix.mul_assoc, hXX', Vd_mul hV, Vd_mul hV]
  have e2 : (1 - K * Xt) * (P * Xᵀ) * ((1 - K * Xt) * (P * Xᵀ))ᵀ =
      Vd V (fun i => (1 - k i) * ((D i)⁻¹ * D i * (D i)⁻¹) * (1 - k i)) := by
    rw [hR, hPV, transpose_mul, transpose_mul, transpose_transpose, Vd_transpose, Vd_transpose]
    rw [show Vd V (fun i => 1 - k i) * (Vd V (fun i => (D i)⁻¹) * Xᵀ) *
        (X * Vd V (fun i => (D i)⁻¹) * Vd V (fun i => 1 - k i)) =
        Vd V (fun i => 1 - k i) * (Vd V (fun i => (D i)⁻¹) * (Xᵀ * X) *
          Vd V (fun i => (D i)⁻¹)) * Vd V (fun i => 1 - k i) by simp only [Matrix.mul_assoc]]
    rw [hXX', Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_mul hV]
  rw [e1, e2, normsq_Vd hV, trace_Vd hV, hR, Vd_transpose, hSs', Vd_mul hV, Vd_mul hV,
    trace_Vd hV, hKK, trace_Vd hV, hSICL, trace_Vd hV]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hk, hw, he, hDdef, padSpec]
  split_ifs with h
  · have hp := hpv i h
    have hden : 0 < sb * s i + sigt ^ 2 * pv i := by
      have := mul_nonneg hsb0 (hs i); positivity
    have hden' : s i * (sb * (pv i)⁻¹) + sigt ^ 2 ≠ 0 := by
      have := mul_nonneg (hs i) (mul_nonneg hsb0 (inv_nonneg.2 hp.le)); positivity
    have hcs : c ^ 2 + sig ^ 2 = sb := by rw [hsb]; ring
    rw [hcs]
    have hp' := hp.ne'
    set Q := sb * s i + sigt ^ 2 * pv i with hQ
    have hQ0 : Q ≠ 0 := hden.ne'
    have hwq : s i * (sb * (pv i)⁻¹) + sigt ^ 2 = Q / pv i := by
      rw [hQ]; field_simp
    rw [hwq]
    field_simp
    ring
  · simp

end C1

end SFTvsICL


namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C1

theorem part_sft {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τ : Fin d → ℝ) (hSth : Sth.PosSemidef) (hsig : 0 ≤ sig) (hc : 0 ≤ c)
    (hsigt : 0 < sigt) (h31 : Assumption31 X Xt Sstar V r pv s τ) (h32 : Assumption32 X Sth c)
    (hsc : 0 < sig + c) (hspos : ∀ i : Fin d, r ≤ (i : ℕ) → 0 < s i) (lam : ℝ) (hlam : 0 ≤ lam)
    (hpos : ∀ i : Fin d, (i : ℕ) < r → 0 < (sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i) :
    errSFT X Xt μθ Sth sig Sstar sigt lam =
      ENNReal.ofReal (∑ i : Fin d, if (i : ℕ) < r then
        (1 - (sig ^ 2 + c ^ 2) * s i / ((sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i)) ^ 2 *
            (τ i + vdot V μθ i ^ 2 + 2 * (sig ^ 2 + c ^ 2) / pv i) +
          ((sig ^ 2 + c ^ 2) * s i / ((sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i)) ^ 2 *
            (sigt ^ 2 / s i + sigt ^ 2 / s i)
        else sigt ^ 2 / s i + sigt ^ 2 / s i) := by
  obtain ⟨hVo, hrd, hXX, hXtXt, hSs, hpv, hs, hτ⟩ := h31
  obtain ⟨hV, hV'⟩ := orth_facts hVo
  set D := padSpec r pv with hDdef
  set sb := sig ^ 2 + c ^ 2 with hsb
  have hsbpos : 0 < sb := by
    rcases lt_or_eq_of_le hsig with h | h
    · have := pow_pos h 2; positivity
    · have : 0 < c := by rw [← h] at hsc; linarith
      have := pow_pos this 2; positivity
  have hXX' : Xᵀ * X = Vd V D := hXX
  have hXtXt' : Xtᵀ * Xt = Vd V s := hXtXt
  have hSs' : Sstar = Vd V τ := hSs
  have hD : ∀ i, 0 ≤ D i := padSpec_nonneg hpv
  set e : Fin d → ℝ := fun i => sb * (D i)⁻¹ with he
  set f : Fin d → ℝ := fun i => (e i)⁻¹ with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => inv_nonneg.2 (mul_nonneg hsbpos.le (inv_nonneg.2 (hD i)))
  set Sg := sigmaPre X Sth sig with hSg
  have hSig : Sg = Vd V e := sigmaPre_eq X Sth V sig c pv h32 hV hXX'
  have hSstarP : Sstar.PosSemidef := hSs' ▸ Vd_posSemidef τ hτ
  have hpS : pinv Sg = Vd V f := by rw [hSig, pinv_Vd hV]
  set a : Fin d → ℝ := fun i => 1 / sigt ^ 2 * s i + lam * f i with ha
  have hA : sftMat Xt Sg sigt lam = Vd V a := by
    unfold sftMat
    rw [hXtXt', hpS, Vd_smul, Vd_smul, Vd_add]
  set a' : Fin d → ℝ := fun i => (a i)⁻¹ with ha'
  have hpA : pinv (sftMat Xt Sg sigt lam) = Vd V a' := by rw [hA, pinv_Vd hV]
  have hSSFT : sigmaSFT Xt Sg sigt lam =
      Vd V (fun i => a' i * (lam ^ 2 * f i + 1 / sigt ^ 2 * s i) * a' i) := by
    unfold sigmaSFT
    rw [hpA, hpS, hXtXt', Vd_smul, Vd_smul, Vd_add, Vd_mul hV, Vd_mul hV]
  have hSSFTP : (sigmaSFT Xt Sg sigt lam).PosSemidef := by
    rw [hSSFT]
    refine Vd_posSemidef _ fun i => ?_
    have : 0 ≤ lam ^ 2 * f i + 1 / sigt ^ 2 * s i := by
      have := hf0 i; have := hs i; positivity
    nlinarith [mul_self_nonneg (a' i)]
  set P := pinv (Xᵀ * X) with hP
  have hPV : P = Vd V (fun i => (D i)⁻¹) := by rw [hP, hXX', pinv_Vd hV]
  set Bm := lam • (Vd V a' * Vd V f * (P * Xᵀ)) with hBm
  set Cm := (1 / sigt ^ 2) • (Vd V a' * Xtᵀ) with hCm
  unfold errSFT
  rw [← hSg]
  rw [mse_linear' X Xt μθ Sth Sstar (sigmaSFT Xt Sg sigt lam) sig sigt c hSth hSstarP hSSFTP h32
    Bm Cm _ (fun w' => by
      simp only [thetaSFT, thetaPre, hpA, hpS, ← hP, hBm, hCm, smul_mulVec,
        ← mulVec_mulVec, mulVec_smul, mulVec_add]
      abel)]
  set Di : Fin d → ℝ := fun i => (D i)⁻¹ with hDi
  have e1 : Bm * X = Vd V (fun i => lam * (a' i * (f i * (Di i * D i)))) := by
    have : Bm * X = lam • (Vd V a' * (Vd V f * (Vd V Di * (Xᵀ * X)))) := by
      rw [hBm, hPV]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, hXX', Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_smul]
  have e2 : Bm * Bmᵀ = Vd V (fun i => lam * (lam * (a' i * (f i * (Di i * (D i *
      (Di i * (f i * a' i)))))))) := by
    have : Bm * Bmᵀ = lam • lam • (Vd V a' * (Vd V f * (Vd V Di * ((Xᵀ * X) *
        (Vd V Di * (Vd V f * Vd V a')))))) := by
      rw [hBm, hPV]
      simp only [transpose_smul, transpose_mul, transpose_transpose, Vd_transpose,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [this, hXX', Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_mul hV, Vd_smul,
      Vd_smul]
  have e3 : 1 - Cm * Xt = Vd V (fun i => 1 - 1 / sigt ^ 2 * (a' i * s i)) := by
    have : Cm * Xt = (1 / sigt ^ 2) • (Vd V a' * (Xtᵀ * Xt)) := by
      rw [hCm]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, hXtXt', Vd_mul hV, Vd_smul, Vd_one_sub hV']
  have e4 : Cm * Cmᵀ = Vd V (fun i => 1 / sigt ^ 2 * (1 / sigt ^ 2 * (a' i * (s i * a' i)))) := by
    have : Cm * Cmᵀ = (1 / sigt ^ 2) • (1 / sigt ^ 2) • (Vd V a' * ((Xtᵀ * Xt) * Vd V a')) := by
      rw [hCm]
      simp only [transpose_smul, transpose_mul, transpose_transpose, Vd_transpose,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [this, hXtXt', Vd_mul hV, Vd_mul hV, Vd_smul, Vd_smul]
  rw [e1, e2, normsq_Vd hV, trace_Vd hV, e3, Vd_transpose, hSs', Vd_mul hV, Vd_mul hV,
    trace_Vd hV, e4, trace_Vd hV, hSSFT, trace_Vd hV]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcs : c ^ 2 + sig ^ 2 = sb := by rw [hsb]; ring
  rw [hcs]
  have hst := hsigt.ne'
  simp only [ha', ha, hf, he, hDi, hDdef, padSpec]
  split_ifs with h
  · have hp := hpv i h
    have hp' := hp.ne'
    set Q := sb * s i + lam * sigt ^ 2 * pv i with hQ
    have hQ0 : Q ≠ 0 := (hpos i h).ne'
    have haq : 1 / sigt ^ 2 * s i + lam * (sb * (pv i)⁻¹)⁻¹ = Q / (sigt ^ 2 * sb) := by
      rw [hQ]; field_simp
    rw [haq]
    by_cases hsi : s i = 0
    · rw [hsi] at hQ ⊢
      simp only [mul_zero, zero_mul, zero_div, div_zero, sub_zero, add_zero]
      field_simp
      rw [hQ]
      ring
    · field_simp
      ring
  · have hsi := hspos i (not_lt.1 h)
    simp only [_root_.inv_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    field_simp
    ring

end C1

end SFTvsICL

open SFTvsICL Matrix MeasureTheory
open scoped ENNReal

theorem solution {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τ : Fin d → ℝ) (hSth : Sth.PosSemidef) (hsig : 0 ≤ sig) (hc : 0 ≤ c)
    (hsigt : 0 < sigt) (h31 : Assumption31 X Xt Sstar V r pv s τ) (h32 : Assumption32 X Sth c) :
    errPre Nt X μθ Sth sig Sstar sigt =
        ENNReal.ofReal (∑ i, τ i + ∑ i : Fin d, if (i : ℕ) < r then
          vdot V μθ i ^ 2 + (sig ^ 2 + c ^ 2) / pv i + (sig ^ 2 + c ^ 2) / pv i else 0) ∧
      errICL X Xt μθ Sth sig Sstar sigt =
        ENNReal.ofReal (∑ i : Fin d, if (i : ℕ) < r then
          (sigt ^ 2 * pv i / ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i)) ^ 2 *
              (τ i + vdot V μθ i ^ 2 + (sig ^ 2 + c ^ 2) / pv i) +
            sigt ^ 2 * (sig ^ 2 + c ^ 2) ^ 2 * s i /
              ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i) ^ 2 +
            sigt ^ 2 * (sig ^ 2 + c ^ 2) / ((sig ^ 2 + c ^ 2) * s i + sigt ^ 2 * pv i)
          else τ i) ∧
      (0 < sig + c → (∀ i : Fin d, r ≤ (i : ℕ) → 0 < s i) →
        ∀ lam : ℝ, 0 ≤ lam →
          (∀ i : Fin d, (i : ℕ) < r → 0 < (sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i) →
          errSFT X Xt μθ Sth sig Sstar sigt lam =
            ENNReal.ofReal (∑ i : Fin d, if (i : ℕ) < r then
              (1 - (sig ^ 2 + c ^ 2) * s i / ((sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i)) ^ 2 *
                  (τ i + vdot V μθ i ^ 2 + 2 * (sig ^ 2 + c ^ 2) / pv i) +
                ((sig ^ 2 + c ^ 2) * s i / ((sig ^ 2 + c ^ 2) * s i + lam * sigt ^ 2 * pv i)) ^ 2 *
                  (sigt ^ 2 / s i + sigt ^ 2 / s i)
              else sigt ^ 2 / s i + sigt ^ 2 / s i)) :=
  ⟨C1.part_pre X Xt μθ Sth Sstar V sig c sigt pv s τ hSth h31 h32,
    C1.part_icl X Xt μθ Sth Sstar V sig c sigt pv s τ hSth hsigt h31 h32,
    fun hsc hspos lam hlam hpos => C1.part_sft X Xt μθ Sth Sstar V sig c sigt pv s τ hSth hsig hc
      hsigt h31 h32 hsc hspos lam hlam hpos⟩
