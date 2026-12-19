-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_7_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:49:58.774015+00:00
-- url     : https://prove2.me/submissions/1ed853f2-0a57-4068-89b4-f6929643c353
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_14.hex_d3.Thm_UniformKIV_zaitsev_lemma_7_1

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.Z72

lemma std_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    (stdGaussian E).map (fun x => ⟪v, x⟫_ℝ) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  simpa [innerSL_apply_apply] using h

lemma exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  linarith [le_abs_self (Real.exp x - 1 - x)]

variable {k : ℕ}

lemma coord_abs_le (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

lemma coord_mgf_le (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (j : Fin k) {t : ℝ} (ht : |t| * a ≤ 1) :
    ∫ x, Real.exp (t * x j) ∂ρ ≤ Real.exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ) := by
  have hcm : Continuous (fun x : EuclideanSpace ℝ (Fin k) => x j) := by fun_prop
  have ha0 : 0 ≤ a := by
    obtain ⟨x, hx⟩ := hb.exists; exact (norm_nonneg x).trans hx
  have hbj : ∀ᵐ x ∂ρ, |x j| ≤ a := hb.mono fun x hx => (coord_abs_le x j).trans hx
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin k) => x j) ρ :=
    (integrable_const a).mono' hcm.aestronglyMeasurable (hbj.mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hx)
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin k) => x j ^ 2) ρ :=
    (integrable_const (a ^ 2)).mono' (hcm.pow 2).aestronglyMeasurable (hbj.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hie : Integrable (fun x : EuclideanSpace ℝ (Fin k) => Real.exp (t * x j)) ρ :=
    (integrable_const (Real.exp (|t| * a))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul hcm)).aestronglyMeasurable)
      (hbj.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        calc t * x j ≤ |t * x j| := le_abs_self _
          _ = |t| * |x j| := abs_mul _ _
          _ ≤ |t| * a := mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hmj : ∫ x, x j ∂ρ = 0 := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (show Integrable (fun x : EuclideanSpace ℝ (Fin k) => x) ρ from
        (integrable_const a).mono' aestronglyMeasurable_id hb)
    have e : ∫ x, x j ∂ρ = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j) (∫ x, x ∂ρ) := this
    rw [e, hmean, map_zero]
  have hpt : ∀ᵐ x ∂ρ, Real.exp (t * x j) ≤ 1 + t * x j + t ^ 2 * x j ^ 2 := hbj.mono fun x hx => by
    have h1 : |t * x j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans ht
    have := exp_le_quad h1
    calc Real.exp (t * x j) ≤ 1 + t * x j + (t * x j) ^ 2 := this
      _ = 1 + t * x j + t ^ 2 * x j ^ 2 := by ring
  calc ∫ x, Real.exp (t * x j) ∂ρ ≤ ∫ x, (1 + t * x j + t ^ 2 * x j ^ 2) ∂ρ :=
        integral_mono_ae hie (((integrable_const 1).add (hi1.const_mul t)).add (hi2.const_mul _)) hpt
    _ = 1 + t ^ 2 * ∫ x, x j ^ 2 ∂ρ := by
        have e1 := integral_add ((integrable_const (1:ℝ)).add (hi1.const_mul t)) (hi2.const_mul (t ^ 2))
        have e2 := integral_add (integrable_const (1:ℝ)) (hi1.const_mul t)
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const_mul, integral_const_mul, hmj]
        simp
    _ ≤ Real.exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ) := by
        have := Real.add_one_le_exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ); linarith


lemma coord_exp_int (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (j : Fin k) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) => Real.exp (t * x j)) ρ := by
  have hcm : Continuous (fun x : EuclideanSpace ℝ (Fin k) => x j) := by fun_prop
  have hbj : ∀ᵐ x ∂ρ, |x j| ≤ a := hb.mono fun x hx => (coord_abs_le x j).trans hx
  exact (integrable_const (Real.exp (|t| * a))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul hcm)).aestronglyMeasurable)
      (hbj.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        calc t * x j ≤ |t * x j| := le_abs_self _
          _ = |t| * |x j| := abs_mul _ _
          _ ≤ |t| * a := mul_le_mul_of_nonneg_left hx (abs_nonneg _))

lemma std_coord (j : Fin k) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun w => w j) = gaussianReal 0 1 := by
  have h := std_map_inner (EuclideanSpace.single j (1 : ℝ))
  have e : (fun x : EuclideanSpace ℝ (Fin k) => ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ) =
      fun x => x j := by
    funext x; rw [EuclideanSpace.inner_single_left]; simp
  rw [e, EuclideanSpace.norm_single] at h
  simpa using h

lemma Y_apply (n : ℕ) (β : ℝ) (p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k))
    (j : Fin k) :
    ((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j = (Real.sqrt n)⁻¹ * ∑ i, (p.1 i) j + β * p.2 j := by
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma exp_Y (n : ℕ) (β t : ℝ) (j : Fin k) :
    (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) =>
      Real.exp (t * ((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j)) =
    fun p => (∏ i, Real.exp (t * (Real.sqrt n)⁻¹ * (p.1 i) j)) * Real.exp (t * β * p.2 j) := by
  funext p
  rw [Y_apply, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.mul_sum, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma mgf_Y_le (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (j : Fin k)
    {t : ℝ} (ht : |t| * a / Real.sqrt n ≤ 1) :
    Integrable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) =>
      Real.exp (t * ((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j))
      ((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))) ∧
    ∫ p, Real.exp (t * ((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j)
      ∂((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))) ≤
      Real.exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ + t ^ 2 * β ^ 2 / 2) := by
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hg : Integrable (fun w : EuclideanSpace ℝ (Fin k) => Real.exp (t * β * w j)) γ := by
    have hm : Measurable (fun w : EuclideanSpace ℝ (Fin k) => w j) := by fun_prop
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * β)
    rw [← std_coord j] at this
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 this
  have hf : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin k) =>
      ∏ i, Real.exp (t * (Real.sqrt n)⁻¹ * (x i) j)) (Measure.pi fun _ : Fin n => ρ) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : EuclideanSpace ℝ (Fin k)) => Real.exp (t * (Real.sqrt n)⁻¹ * y j))
      (fun _ => coord_exp_int ρ hb j _)
  rw [exp_Y]
  refine ⟨hf.mul_prod hg, ?_⟩
  rw [integral_prod_mul (f := fun x : Fin n → EuclideanSpace ℝ (Fin k) =>
      ∏ i, Real.exp (t * (Real.sqrt n)⁻¹ * (x i) j))
    (g := fun w : EuclideanSpace ℝ (Fin k) => Real.exp (t * β * w j))]
  rw [integral_fintype_prod_eq_pow (f := fun y : EuclideanSpace ℝ (Fin k) =>
    Real.exp (t * (Real.sqrt n)⁻¹ * y j)), Fintype.card_fin]
  have hgauss : ∫ w, Real.exp (t * β * w j) ∂γ = Real.exp ((t * β) ^ 2 / 2) := by
    have := mgf_gaussianReal (p := γ) (X := fun w => w j) (std_coord j) (t * β)
    simp only [mgf] at this
    rw [this]; congr 1; simp
  rw [hgauss]
  have hco : |t * (Real.sqrt n)⁻¹| * a ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hnr]
    calc |t| * (Real.sqrt n)⁻¹ * a = |t| * a / Real.sqrt n := by ring
      _ ≤ 1 := ht
  have h1 := coord_mgf_le ρ hb hmean j hco
  have h0 : 0 ≤ ∫ x, Real.exp (t * (Real.sqrt n)⁻¹ * x j) ∂ρ :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have h2 : (∫ x, Real.exp (t * (Real.sqrt n)⁻¹ * x j) ∂ρ) ^ n ≤
      Real.exp ((t * (Real.sqrt n)⁻¹) ^ 2 * ∫ x, x j ^ 2 ∂ρ) ^ n := pow_le_pow_left₀ h0 h1 n
  rw [← Real.exp_nat_mul] at h2
  have e : (n : ℝ) * ((t * (Real.sqrt n)⁻¹) ^ 2 * ∫ x, x j ^ 2 ∂ρ) = t ^ 2 * ∫ x, x j ^ 2 ∂ρ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  rw [e] at h2
  calc (∫ x, Real.exp (t * (Real.sqrt n)⁻¹ * x j) ∂ρ) ^ n * Real.exp ((t * β) ^ 2 / 2)
      ≤ Real.exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ) * Real.exp ((t * β) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 * ∫ x, x j ^ 2 ∂ρ + t ^ 2 * β ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring

end UniformKIV.Z72
open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV
namespace UniformKIV.Z72
variable {k : ℕ}

lemma tail_le (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (j : Fin k)
    {t : ℝ} (s : ℝ) (ht0 : 0 ≤ t) (ht : t * a / Real.sqrt n ≤ 1) :
    ((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).real
      {p | s ≤ |((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j|} ≤
      2 * Real.exp (-t * s + (t ^ 2 * ∫ x, x j ^ 2 ∂ρ + t ^ 2 * β ^ 2 / 2)) := by
  set Q := (Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))
  set Y : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun p => ((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j with hY
  have h1 := mgf_Y_le ρ hb hmean n hn β j (t := t) (by rwa [abs_of_nonneg ht0])
  have h2 := mgf_Y_le ρ hb hmean n hn β j (t := -t) (by rwa [abs_neg, abs_of_nonneg ht0])
  have hsub : {p | s ≤ |Y p|} ⊆ {p | s ≤ Y p} ∪ {p | Y p ≤ -s} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    rcases le_abs'.1 hp with h | h
    · right; simp only [Set.mem_setOf_eq]; linarith
    · left; exact h
  have hA := measure_ge_le_exp_mul_mgf (μ := Q) (X := Y) s ht0 h1.1
  have hB := measure_le_le_exp_mul_mgf (μ := Q) (X := Y) (-s) (neg_nonpos.2 ht0) h2.1
  unfold mgf at hA hB
  have e2 : (-t) ^ 2 = t ^ 2 := by ring
  rw [e2] at h2
  have hA' : Q.real {p | s ≤ Y p} ≤
      Real.exp (-t * s + (t ^ 2 * ∫ x, x j ^ 2 ∂ρ + t ^ 2 * β ^ 2 / 2)) := by
    refine hA.trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left h1.2 (Real.exp_pos _).le
  have hB' : Q.real {p | Y p ≤ -s} ≤
      Real.exp (-t * s + (t ^ 2 * ∫ x, x j ^ 2 ∂ρ + t ^ 2 * β ^ 2 / 2)) := by
    refine hB.trans ?_
    rw [Real.exp_add, show -(-t) * -s = -t * s by ring]
    exact mul_le_mul_of_nonneg_left h2.2 (Real.exp_pos _).le
  calc Q.real {p | s ≤ |Y p|} ≤ Q.real ({p | s ≤ Y p} ∪ {p | Y p ≤ -s}) :=
        measureReal_mono hsub
    _ ≤ Q.real {p | s ≤ Y p} + Q.real {p | Y p ≤ -s} := measureReal_union_le _ _
    _ ≤ _ := by linarith


lemma tail_tau (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (ha : 0 < a) (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (n : ℕ) (hn : 1 ≤ n)
    (he : a / Real.sqrt n ≤ Real.exp (-1)) (β : ℝ)
    (hβ : (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2) (j : Fin k) :
    ((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).real
      {p | 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) * Real.sqrt |Real.log (a / Real.sqrt n)| <
        |((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j|} ≤ 2 * (a / Real.sqrt n) := by
  set τ := a / Real.sqrt n with hτdef
  set L := |Real.log τ| with hLdef
  set V := ∫ y, y j ^ 2 ∂ρ
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτ : 0 < τ := div_pos ha hnr
  have hlog : Real.log τ ≤ -1 := by
    have := Real.log_le_log hτ he; rwa [Real.log_exp] at this
  have hL : L = -Real.log τ := abs_of_neg (by linarith)
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hV : 0 ≤ V := integral_nonneg fun y => sq_nonneg _
  set σ := Real.sqrt (V + β ^ 2)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hτsL : τ * Real.sqrt L ≤ σ := by
    have : τ * Real.sqrt L = Real.sqrt (τ ^ 2 * L) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    rw [this]; exact Real.sqrt_le_sqrt (by linarith)
  have hσ : 0 < σ := lt_of_lt_of_le (mul_pos hτ hsL) hτsL
  have hσ2 : σ ^ 2 = V + β ^ 2 := Real.sq_sqrt (by positivity)
  set t := Real.sqrt L / σ
  have ht0 : 0 ≤ t := by positivity
  have ht : t * a / Real.sqrt n ≤ 1 := by
    rw [mul_div_assoc, ← hτdef, div_mul_eq_mul_div, div_le_one hσ]; linarith
  have h := tail_le ρ hb hmean n hn β j (2 * σ * Real.sqrt L) ht0 ht
  have hexp : -t * (2 * σ * Real.sqrt L) + (t ^ 2 * V + t ^ 2 * β ^ 2 / 2) ≤ -L := by
    have e1 : t * (2 * σ * Real.sqrt L) = 2 * L := by
      simp only [t]; field_simp; rw [Real.sq_sqrt (by linarith)]
    have e2 : t ^ 2 * (V + β ^ 2) = L := by
      rw [← hσ2]; simp only [t]; field_simp; rw [Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg t, sq_nonneg β]
  have hτe : Real.exp (-L) = τ := by rw [hL, neg_neg, Real.exp_log hτ]
  calc _ ≤ ((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).real
        {p | 2 * σ * Real.sqrt L ≤ |((Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) j|} :=
        measureReal_mono (by intro p hp; exact le_of_lt (Set.mem_setOf_eq ▸ hp))
    _ ≤ _ := h
    _ ≤ 2 * Real.exp (-L) := by gcongr
    _ = 2 * τ := by rw [hτe]


end UniformKIV.Z72

open UniformKIV.Z72 in
set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (k : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin k, i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin k)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin k)), IsClosed X →
        ((((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          (((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p => p.1 + β • p.2))
            {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤
              c3 * (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)|}).toReal +
            c4 * (k : ℝ) * (a / Real.sqrt n) := by
  obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, H⟩ := UniformKIV.zaitsev_lemma_7_1
  refine ⟨c1, max c2 1, c3, c4 + 2, hc1, lt_max_of_lt_right one_pos, hc3, by linarith, ?_⟩
  intro k ρ _ a ha hb hmean horth hmono ν hν n hn h1 he β hβ X hX
  haveI := hν.1
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnr
  have hτL : 0 ≤ (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| := by
    positivity
  have hβ' : c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 := by
    refine le_trans ?_ hβ
    have := mul_le_mul_of_nonneg_right (le_max_left c2 1) hτL
    nlinarith
  have hβ1 : (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 := by
    refine le_trans ?_ hβ
    have := mul_le_mul_of_nonneg_right (le_max_right c2 1) hτL
    nlinarith
  set P : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ j, |x j| ≤
    2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) * Real.sqrt |Real.log (a / Real.sqrt n)|} with hPdef
  have hP : IsClosed P := by
    simp only [hPdef, Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have key := H k ρ a ha hb hmean horth hmono ν hν n hn h1 he β hβ' (X ∩ P) (hX.inter hP)
    (fun x hx j => hx.2 j)
  set Q := (Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))
  set f : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin k) := fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2 with hfdef
  have hf : Measurable f := by
    have : Continuous f := by fun_prop
    exact this.measurable
  set μ := Q.map f
  set ν' := (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p => p.1 + β • p.2)
  set ε := c3 * (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)|
  have hmono' : (ν' {y | ∃ u ∈ X ∩ P, ∀ j, |y j - u j| ≤ ε}).toReal ≤
      (ν' {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤ ε}).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    rintro y ⟨u, hu, hy⟩; exact ⟨u, hu.1, hy⟩
  have htail : μ.real Pᶜ ≤ 2 * k * (a / Real.sqrt n) := by
    have hsub : Pᶜ ⊆ ⋃ j, {y : EuclideanSpace ℝ (Fin k) | 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
        Real.sqrt |Real.log (a / Real.sqrt n)| < |y j|} := by
      intro y hy
      simp only [hPdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hy
      obtain ⟨j, hj⟩ := hy
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hj : ∀ j : Fin k, μ.real {y : EuclideanSpace ℝ (Fin k) |
        2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
        Real.sqrt |Real.log (a / Real.sqrt n)| < |y j|} ≤ 2 * (a / Real.sqrt n) := by
      intro j
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
      have hms : MeasurableSet {y : EuclideanSpace ℝ (Fin k) |
          2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)| < |y j|} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [map_measureReal_apply hf hms]
      refine tail_tau ρ ha hb hmean n hn he β ?_ j
      refine le_trans ?_ hβ1
      have h0 : 0 ≤ (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| := by positivity
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk
      nlinarith
    calc ∑ j, μ.real _ ≤ ∑ _j : Fin k, 2 * (a / Real.sqrt n) := Finset.sum_le_sum fun j _ => hj j
      _ = 2 * k * (a / Real.sqrt n) := by simp; ring
  have hsplit : μ.real X ≤ μ.real (X ∩ P) + μ.real Pᶜ := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ P
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have key' : μ.real (X ∩ P) ≤ (ν' {y | ∃ u ∈ X ∩ P, ∀ j, |y j - u j| ≤ ε}).toReal +
      c4 * (k : ℝ) * (a / Real.sqrt n) := key
  show μ.real X ≤ _
  nlinarith
