-- Prove2me | solution 1 for MLLangevin.ConvexA2.confluence_canonical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:37:36.92864+00:00
-- url     : https://prove2.me/submissions/fa0de6b2-6eae-4d41-bbe3-c97d1e027d0d

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_0f.hex_4c.Def_MLLangevin_ConvexA2_Setting
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem measurable_splice {E : Type*} [MeasurableSpace E] (m : ℕ) :
    Measurable (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold splice
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply (k - m)).comp measurable_snd

theorem splice_law {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun p => splice m p.1 p.2) = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_splice m) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hset : (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) ⁻¹' (Set.pi (↑s) t)
      = (Set.pi (↑(s.filter (· < m))) t) ×ˢ
          (Set.pi (↑((s.filter (fun i => ¬ i < m)).image (· - m))) (fun j => t (j + m))) := by
    ext ⟨z, z'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · intro H
      refine ⟨fun i ⟨his, him⟩ => by simpa [him] using H i his, ?_⟩
      rintro j ⟨i, ⟨his, him⟩, rfl⟩
      have := H i his
      rw [if_neg him] at this
      rwa [Nat.sub_add_cancel (not_lt.mp him)]
    · rintro ⟨H1, H2⟩ i his
      split_ifs with him
      · exact H1 i ⟨his, him⟩
      · have := H2 (i - m) ⟨i, ⟨his, him⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.mp him)] at this
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  rw [Finset.prod_image]
  · rw [← Finset.prod_filter_mul_prod_filter_not s (· < m)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2)]
  · intro i hi j hj hij
    have hi' := not_lt.mp (Finset.mem_filter.mp hi).2
    have hj' := not_lt.mp (Finset.mem_filter.mp hj).2
    simp only at hij
    omega

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section splice
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem lintegral_splice (m : ℕ) (F : (ℕ → E) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫⁻ z, ∫⁻ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  conv_lhs => rw [← splice_law μ m]
  rw [lintegral_map hF (measurable_splice m)]
  exact lintegral_prod _ (hF.comp (measurable_splice m)).aemeasurable

theorem integral_splice (m : ℕ) (F : (ℕ → E) → ℝ)
    (hF : Integrable F (Measure.infinitePi fun _ : ℕ => μ)) :
    ∫ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫ z, ∫ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  have hF' := hF
  rw [← splice_law μ m] at hF'
  conv_lhs => rw [← splice_law μ m]
  rw [integral_map (measurable_splice m).aemeasurable hF'.aestronglyMeasurable]
  exact integral_prod _ (hF'.comp_measurable (measurable_splice m))

theorem shift_law (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun z k => z (k + m))
      = Measure.infinitePi fun _ : ℕ => μ := by
  have hmeas : Measurable (fun (z : ℕ → E) k => z (k + m)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  conv_lhs => rw [← splice_law μ m]
  rw [Measure.map_map hmeas (measurable_splice m)]
  have : (fun (z : ℕ → E) k => z (k + m)) ∘ (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2)
      = Prod.snd := by
    funext p; funext k; simp [splice]
  rw [this, Measure.map_snd_prod]; simp

theorem lintegral_eval_zero (G : E → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫⁻ ξ, G ξ ∂μ := by
  rw [← lintegral_map hG (measurable_pi_apply 0), Measure.infinitePi_map_eval]

theorem integral_eval_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (hG : AEStronglyMeasurable G μ) :
    ∫ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ ξ, G ξ ∂μ := by
  have hm := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
  rw [← hm] at hG
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hG, hm]

end splice

section euler
variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

@[simp] theorem eulerSeq_zero (x : SDEState d) (z : ℕ → SDEState d) :
    eulerSeq b σ h x z 0 = x := rfl

theorem eulerSeq_succ (x : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x z (n + 1) = eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n := rfl

theorem eulerSeq_congr (x : SDEState d) (z z' : ℕ → SDEState d) (n : ℕ)
    (hz : ∀ k < n, z k = z' k) : eulerSeq b σ h x z n = eulerSeq b σ h x z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ, ih (fun k hk => hz k (by omega)), hz n (by omega)]

theorem eulerSeq_splice_le (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (k : ℕ) (hk : k ≤ m) :
    eulerSeq b σ h x (splice m z z') k = eulerSeq b σ h x z k :=
  eulerSeq_congr b σ h x _ _ k (fun j hj => by simp [splice, show j < m by omega])

theorem eulerSeq_splice_add (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x (splice m z z') (m + n)
      = eulerSeq b σ h (eulerSeq b σ h x z m) z' n := by
  induction n with
  | zero => simpa using eulerSeq_splice_le b σ h x m z z' m le_rfl
  | succ n ih =>
    rw [← add_assoc, eulerSeq_succ, ih, eulerSeq_succ]
    congr 2
    simp [splice]

theorem measurable_eulerSeq (hb : Measurable b) (n : ℕ) :
    Measurable (fun p : SDEState d × (ℕ → SDEState d) => eulerSeq b σ h p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    simp only [eulerSeq_succ]
    exact (ih.add ((hb.comp ih).const_smul h)).add
      (((measurable_pi_apply n).comp measurable_snd).const_smul σ)

theorem measurable_eulerSeq_z (hb : Measurable b) (x : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x z n) :=
  (measurable_eulerSeq b σ h hb n).comp (measurable_const.prodMk measurable_id)

/-- One Euler drift step contracts: `|x + h b(x) − y − h b(y)|² ≤ (1 − 2αh + h²L²)|x − y|²`. -/
theorem drift_step_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hh : 0 ≤ h) (x y : SDEState d) :
    ‖(x + h • b x) - (y + h • b y)‖ ^ 2 ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have e : (x + h • b x) - (y + h • b y) = (x - y) + h • (b x - b y) := by
    rw [smul_sub]; abel
  rw [e, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : inner ℝ (x - y) (b x - b y) ≤ -α * ‖x - y‖ ^ 2 := by
    have := hC y x
    rw [real_inner_comm, norm_sub_rev] at this
    exact this
  have h2 : ‖b x - b y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLip x y) 2
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 (sq_nonneg h)]

theorem eulerSeq_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 ≤ α) (hαL : α ≤ L) (hh : 0 ≤ h)
    (x y : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
      ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ]
    have e : eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n -
        (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n) + σ • z n)
        = (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n)) -
          (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n)) := by abel
    rw [e]
    refine (drift_step_contract b h hLip hC hh _ _).trans ?_
    have hq : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (1 - α * h), mul_le_mul hαL hαL hα (hα.trans hαL), sq_nonneg h]
    calc (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
        ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

end euler

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h0 : (gaussianReal 0 v)[id] = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := v)
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 v) measurable_id.aemeasurable h0
  rw [variance_id_gaussianReal] at this
  rw [this]; rfl

theorem integrable_sq_gaussianReal (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {d : ℕ}

theorem measurable_toLp : Measurable (fun x : Fin d → ℝ => (WithLp.toLp 2 x : SDEState d)) := by
  fun_prop

theorem integrable_gaussInc_iff (s : ℝ) {F : SDEState d → ℝ} (hF : AEStronglyMeasurable F (gaussInc d s)) :
    Integrable F (gaussInc d s) ↔
      Integrable (fun x : Fin d → ℝ => F (WithLp.toLp 2 x))
        (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  exact integrable_map_measure hF measurable_toLp.aemeasurable

theorem integral_gaussInc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ)
    (F : SDEState d → G) (hF : AEStronglyMeasurable F (gaussInc d s)) :
    ∫ ξ, F ξ ∂gaussInc d s
      = ∫ x, F (WithLp.toLp 2 x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  rw [integral_map measurable_toLp.aemeasurable hF]

theorem integrable_norm_sq_gaussInc (s : ℝ) : Integrable (fun ξ : SDEState d => ‖ξ‖ ^ 2) (gaussInc d s) := by
  rw [integrable_gaussInc_iff s (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _)

theorem integral_norm_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) :
    ∫ ξ, ‖ξ‖ ^ 2 ∂gaussInc d s = d * s := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval
    (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _))]
  have : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop), integral_sq_gaussianReal, Real.coe_toNNReal _ hs]
  simp [this]

theorem integrable_gaussInc_id (s : ℝ) : Integrable (fun ξ : SDEState d => ξ) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_norm_sq_gaussInc s).add (integrable_const (1:ℝ)))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]

theorem integral_inner_gaussInc (s : ℝ) (v : SDEState d) :
    ∫ ξ, inner ℝ v ξ ∂gaussInc d s = 0 := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i) (by fun_prop), integral_mul_const,
      integral_id_gaussianReal, zero_mul]
  · exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i)
      ((memLp_id_gaussianReal 1).integrable le_rfl |>.mul_const _)

theorem integral_id_gaussInc (s : ℝ) : ∫ ξ, ξ ∂gaussInc d s = (0 : SDEState d) := by
  have h : ∀ v : SDEState d, inner ℝ v (∫ ξ, ξ ∂gaussInc d s) = 0 := fun v => by
    rw [← integral_inner (integrable_gaussInc_id s)]; exact integral_inner_gaussInc s v
  simpa using h (∫ ξ, ξ ∂gaussInc d s)

theorem integral_norm_add_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) (y : SDEState d) (c : ℝ) :
    ∫ ξ, ‖y + c • ξ‖ ^ 2 ∂gaussInc d s = ‖y‖ ^ 2 + c ^ 2 * (d * s) := by
  have e : ∀ ξ : SDEState d, ‖y + c • ξ‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * inner ℝ y ξ + c ^ 2 * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [e]
  have i1 : Integrable (fun ξ : SDEState d => inner ℝ y ξ) (gaussInc d s) :=
    (integrable_gaussInc_id s).const_inner y
  rw [integral_add (by fun_prop) ((integrable_norm_sq_gaussInc s).const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_gaussInc, integral_norm_sq_gaussInc s hs]
  simp

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

theorem continuous_of_normLip {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (g : E → F) {L : ℝ} (hLip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := (max L 0).toNNReal) (fun x y => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- one-step drift inequality behind (48). -/
theorem drift_step_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (y xs : SDEState d) :
    ‖y + h • b y - xs‖ ^ 2 ≤ (1 - α * h / 2) * ‖y - xs‖ ^ 2 + h * (‖b xs‖ ^ 2 * (1 / α + h)) := by
  have hL : 0 < L ^ 2 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0] at hhα; simp at hhα; linarith
    · positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have e : y + h • b y - xs = ((y + h • b y) - (xs + h • b xs)) + h • b xs := by abel
  have hc := drift_step_contract b h hLip hC hh.le y xs
  set A := (y + h • b y) - (xs + h • b xs)
  rw [e, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hh, inner_smul_right]
  have hin : 2 * (h * inner ℝ A (b xs)) ≤ α * h * ‖A‖ ^ 2 + h / α * ‖b xs‖ ^ 2 := by
    have h1 : inner ℝ A (b xs) ≤ ‖A‖ * ‖b xs‖ := real_inner_le_norm _ _
    have h2 : 2 * (‖A‖ * ‖b xs‖) ≤ α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α := by
      rw [← sub_nonneg]
      have : α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α - 2 * (‖A‖ * ‖b xs‖)
          = (α * ‖A‖ - ‖b xs‖) ^ 2 / α := by field_simp; ring
      rw [this]; positivity
    have : 2 * (h * inner ℝ A (b xs)) ≤ h * (α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α) := by nlinarith
    calc _ ≤ _ := this
      _ = _ := by ring
  have hq : (1 + α * h) * (1 - 2 * α * h + h ^ 2 * L ^ 2) ≤ 1 - α * h / 2 := by
    nlinarith [mul_pos hα hh, mul_le_mul_of_nonneg_left hhL hh.le]
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 1 + α * h)
  have h2 := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖y - xs‖)
  have e2 : h / α * ‖b xs‖ ^ 2 + (h * ‖b xs‖) ^ 2 = h * (‖b xs‖ ^ 2 * (1 / α + h)) := by ring
  nlinarith

/-- One Gaussian step: `E|y + h b(y) + σ ξ − x⋆|² = |y + h b(y) − x⋆|² + σ² d h`. -/
theorem lintegral_one_step (hh : 0 ≤ h) (y xs : SDEState d) :
    ∫⁻ ξ, ENNReal.ofReal (‖y + h • b y + σ • ξ - xs‖ ^ 2) ∂gaussInc d h
      = ENNReal.ofReal (‖y + h • b y - xs‖ ^ 2 + σ ^ 2 * (d * h)) := by
  have e : ∀ ξ : SDEState d, y + h • b y + σ • ξ - xs = (y + h • b y - xs) + σ • ξ := fun ξ => by abel
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_norm_add_sq_gaussInc h hh]
  · have hi := (integrable_norm_sq_gaussInc (d := d) h)
    refine Integrable.mono' ((hi.const_mul (2 * σ ^ 2)).add (integrable_const (2 * ‖y + h • b y - xs‖ ^ 2)))
      (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, Pi.add_apply]
    have := norm_add_le (y + h • b y - xs) (σ • ξ)
    rw [norm_smul, Real.norm_eq_abs] at this
    have hσ : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    nlinarith [sq_nonneg (‖y + h • b y - xs‖ - |σ| * ‖ξ‖), norm_nonneg (y + h • b y - xs + σ • ξ),
      abs_nonneg σ, norm_nonneg ξ, norm_nonneg (y + h • b y - xs)]
  · exact Filter.Eventually.of_forall fun ξ => sq_nonneg _

theorem lintegral_eulerSeq_succ (hb : Measurable b) (x : SDEState d) (n : ℕ)
    (F : SDEState d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (eulerSeq b σ h x z (n + 1)) ∂noiseLaw d h
      = ∫⁻ z, ∫⁻ ξ, F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ) ∂gaussInc d h
          ∂noiseLaw d h := by
  unfold noiseLaw
  rw [lintegral_splice (gaussInc d h) n (fun z => F (eulerSeq b σ h x z (n + 1)))
    (hF.comp (measurable_eulerSeq_z b σ h hb x (n + 1)))]
  congr 1; funext z
  simp_rw [eulerSeq_splice_add]
  rw [← lintegral_eval_zero (gaussInc d h)
    (fun ξ => F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ)) (by fun_prop)]
  rfl

/-- Lemma 5.1 (i) at the grid times (canonical form). -/
theorem eulerSeq_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hb := hbc.measurable
  have hL : 0 < L := hα.trans_le hαL
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    have : h * L ^ 2 ≤ α / 2 := by
      rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
    nlinarith [mul_le_mul hαL hαL hα.le hL.le, mul_pos hα hh]
  set K : ℝ := ‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α) + σ ^ 2 * d with hK
  have hC2 : ‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α = 2 * K / α := by
    rw [hK]; field_simp
  rw [hC2]
  have hK0 : 0 ≤ K := by positivity
  -- stronger induction: u_n ≤ q^n u0 + C(1 - q^n)
  suffices H : ∀ n, ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) by
    refine (H n).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
    have : 0 ≤ 2 * K / α := by positivity
    nlinarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lintegral_eulerSeq_succ b σ h hb x n (fun y => ENNReal.ofReal (‖y - xs‖ ^ 2)) (by fun_prop)]
    simp_rw [lintegral_one_step b σ h hh.le]
    calc ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) - xs‖ ^ 2
            + σ ^ 2 * (d * h)) ∂noiseLaw d h
        ≤ ∫⁻ z, (ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2)
            + ENNReal.ofReal (h * K)) ∂noiseLaw d h := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := drift_step_moment b h hLip hC hα hαL hh hhα (eulerSeq b σ h x z n) xs
          have hhb : h * (‖b xs‖ ^ 2 * (1 / α + h)) ≤ h * (‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α)) := by
            have : 1 / α + h ≤ α / (2 * L ^ 2) + 1 / α := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) hh.le
          rw [hK]; nlinarith
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
            + ENNReal.ofReal (h * K) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
            exact (ENNReal.measurable_ofReal.comp
              ((((measurable_eulerSeq_z b σ h hb x n).sub_const xs).norm).pow_const 2))),
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
            + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) + ENNReal.ofReal (h * K) := by gcongr
      _ = ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ (n + 1)
            + 2 * K / α * (1 - (1 - α * h / 2) ^ (n + 1))) := by
          have hp : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
          have hp1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith [mul_pos hα hh])
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by
            apply mul_nonneg hq0; nlinarith [sq_nonneg ‖x - xs‖, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) hα.le])
            (by positivity)]
          congr 1
          rw [pow_succ]; field_simp; ring

end

section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

theorem hasDerivAt_gaussianPDFReal (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have e : gaussianPDFReal 0 v = fun y => (√(2 * π * v))⁻¹ * rexp (-(2 * (v : ℝ))⁻¹ * y ^ 2) := by
    rw [gaussianPDFReal_def]; funext y; congr 2
    rcases eq_or_ne (v : ℝ) 0 with hv | hv
    · simp [hv]
    · field_simp; ring
  rw [e]
  have := (((hasDerivAt_pow 2 x).const_mul (-(2 * (v : ℝ))⁻¹)).exp).const_mul (√(2 * π * v))⁻¹
  refine this.congr_deriv ?_
  rcases eq_or_ne (v : ℝ) 0 with hv | hv
  · simp [hv]
  · field_simp; ring

theorem integrable_mul_gaussianPDFReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 v x) := by
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : (0 : ℝ) < v := by positivity
  have := (integrable_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹) (by positivity)).const_mul
    (√(2 * π * v))⁻¹
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal_def, sub_zero]
  rw [show -(x ^ 2) / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 by field_simp]
  ring

/-- Gaussian integration by parts (Stein's identity) for `𝒩(0, v)`. -/
theorem stein_gaussianReal (v : ℝ≥0) (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (C : ℝ) (hFb : ∀ x, |F x| ≤ C) (hF'b : ∀ x, |F' x| ≤ C) (hF'm : Measurable F') :
    ∫ x, x * F x ∂gaussianReal 0 v = v * ∫ x, F' x ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < v := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hp := integrable_gaussianPDFReal 0 v
  have hxp := integrable_mul_gaussianPDFReal v
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F) (v := gaussianPDFReal 0 v)
    (u' := F') (v' := fun x => -(x / v) * gaussianPDFReal 0 v x)
    (fun x _ => hF x) (fun x _ => hasDerivAt_gaussianPDFReal v x) ?_ ?_ ?_
  · have e1 : ∫ x, gaussianPDFReal 0 v x * (x * F x)
        = -(v : ℝ) * ∫ x, F x * (-(x / v) * gaussianPDFReal 0 v x) := by
      rw [← integral_const_mul]
      congr 1; funext x; field_simp
    rw [e1, ibp]
    have : ∫ x, F' x * gaussianPDFReal 0 v x = ∫ x, gaussianPDFReal 0 v x * F' x := by
      congr 1; funext x; ring
    rw [this]; ring
  · -- F * v' integrable
    refine Integrable.mono' ((hxp.norm.const_mul (C / v))) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    have hpn := gaussianPDFReal_nonneg 0 v x
    rw [abs_neg, abs_div, abs_of_pos hvpos, abs_of_nonneg hpn]
    have := hFb x
    have h0 : 0 ≤ |x| / v * gaussianPDFReal 0 v x := by positivity
    calc |F x| * (|x| / v * gaussianPDFReal 0 v x) ≤ C * (|x| / v * gaussianPDFReal 0 v x) :=
          mul_le_mul_of_nonneg_right this h0
      _ = C / v * (|x| * gaussianPDFReal 0 v x) := by ring
  · refine Integrable.mono' (hp.const_mul C) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
    exact mul_le_mul_of_nonneg_right (hF'b x) (gaussianPDFReal_nonneg 0 v x)
  · refine Integrable.mono' (hp.const_mul C) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
    exact mul_le_mul_of_nonneg_right (hFb x) (gaussianPDFReal_nonneg 0 v x)

theorem stein_pi_succ {n : ℕ} (v : ℝ≥0) (j : Fin (n + 1)) (G G' : (Fin (n + 1) → ℝ) → ℝ)
    (hG : ∀ x, HasDerivAt (fun t => G (Function.update x j t)) (G' x) (x j))
    (C : ℝ) (hGb : ∀ x, |G x| ≤ C) (hG'b : ∀ x, |G' x| ≤ C) (hGm : Measurable G)
    (hG'm : Measurable G') :
    ∫ x, x j * G x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v)
      = v * ∫ x, G' x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v) := by
  set μ : Fin (n + 1) → Measure ℝ := fun _ => gaussianReal 0 v
  have mp := measurePreserving_piFinSuccAbove μ j
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have key : ∀ f : (Fin (n + 1) → ℝ) → ℝ, ∫ x, f x ∂(Measure.pi μ)
      = ∫ p, f (e.symm p) ∂((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) :=
    fun f => (mp.symm.integral_comp' f).symm
  have keyI : ∀ f : (Fin (n + 1) → ℝ) → ℝ, Integrable f (Measure.pi μ) →
      Integrable (fun p => f (e.symm p)) ((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) :=
    fun f hf => by
      rw [← mp.symm.integrable_comp_emb e.symm.measurableEmbedding] at hf
      exact hf
  have hint1 : Integrable (fun x : Fin (n + 1) → ℝ => x j * G x) (Measure.pi μ) := by
    refine Integrable.mono' ((integrable_comp_eval (μ := μ) (i := j)
      ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl)).norm.mul_const C)
      (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, id]
    exact mul_le_mul_of_nonneg_left (hGb x) (abs_nonneg _)
  have hint2 : Integrable G' (Measure.pi μ) :=
    Integrable.mono' (integrable_const C) hG'm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hG'b x)
  rw [key, key G', integral_prod_symm _ (keyI _ hint1), integral_prod_symm _ (keyI _ hint2),
    ← integral_const_mul]
  congr 1; funext y
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_same]
  refine stein_gaussianReal v (fun t => G (Fin.insertNth j t y)) (fun t => G' (Fin.insertNth j t y))
    (fun t => ?_) C (fun t => hGb _) (fun t => hG'b _) (hG'm.comp ?_)
  · have := hG (Fin.insertNth j t y)
    simp only [Fin.update_insertNth, Fin.insertNth_apply_same] at this
    exact this
  · exact (e.symm.measurable).comp (measurable_id.prodMk measurable_const)

theorem stein_pi {d : ℕ} (v : ℝ≥0) (j : Fin d) (G G' : (Fin d → ℝ) → ℝ)
    (hG : ∀ x, HasDerivAt (fun t => G (Function.update x j t)) (G' x) (x j))
    (C : ℝ) (hGb : ∀ x, |G x| ≤ C) (hG'b : ∀ x, |G' x| ≤ C) (hGm : Measurable G)
    (hG'm : Measurable G') :
    ∫ x, x j * G x ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)
      = v * ∫ x, G' x ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := j.2; omega⟩
  exact stein_pi_succ v j G G' hG C hGb hG'b hGm hG'm

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

variable {d : ℕ}

theorem toLp_eq_sum (x : Fin d → ℝ) :
    (WithLp.toLp 2 x : SDEState d) = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
  ext i
  simp [Pi.single_apply]

theorem norm_single_one (j : Fin d) : ‖(EuclideanSpace.single j (1:ℝ) : SDEState d)‖ = 1 := by
  simp

theorem abs_iteratedFDeriv_two_single_le (g : SDEState d → ℝ) (y : SDEState d) (j : Fin d) :
    |iteratedFDeriv ℝ 2 g y ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 2 g y‖ := by
  have := (iteratedFDeriv ℝ 2 g y).le_opNorm ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
  simpa [Fin.prod_univ_two, norm_single_one] using this

/-- FTC along the segment, expanded in coordinates. -/
theorem ftc_coords (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (z : SDEState d) (c : ℝ)
    (x : Fin d → ℝ) :
    g (z + c • WithLp.toLp 2 x) - g z
      = ∫ τ in (0:ℝ)..1, c * ∑ j, x j *
          fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hpath : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => z + (τ * c) • (WithLp.toLp 2 x : SDEState d))
      (c • (WithLp.toLp 2 x : SDEState d)) τ := by
    intro τ
    have := ((hasDerivAt_id τ).mul_const c).smul_const (WithLp.toLp 2 x : SDEState d)
    simpa using this.const_add z
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ => g (z + (τ * c) • (WithLp.toLp 2 x : SDEState d)))
      (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • WithLp.toLp 2 x)) τ :=
    fun τ => (hdiff _).hasFDerivAt.comp_hasDerivAt τ (hpath τ)
  have hcont : Continuous (fun τ : ℝ =>
      fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • (WithLp.toLp 2 x : SDEState d))) := by
    fun_prop
  have hint : ∀ τ : ℝ, c * ∑ j, x j *
      fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
      = fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (c • (WithLp.toLp 2 x : SDEState d)) := by
    intro τ
    rw [map_smul, toLp_eq_sum x, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  simp_rw [hint]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
    (hcont.intervalIntegrable 0 1)]
  simp


theorem integrable_coord (s : ℝ) (j : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j) (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) :=
  integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := j)
    (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)

theorem hasDerivAt_update_path (z : SDEState d) (a : ℝ) (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => z + a • (WithLp.toLp 2 (Function.update x j t) : SDEState d))
      (a • EuclideanSpace.single j (1:ℝ)) t := by
  have e : (fun t : ℝ => z + a • (WithLp.toLp 2 (Function.update x j t) : SDEState d))
      = fun t => (z + a • (WithLp.toLp 2 (Function.update x j 0) : SDEState d))
          + (t * a) • EuclideanSpace.single j (1:ℝ) := by
    funext t
    ext i
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [e]
  have := ((hasDerivAt_id t).mul_const a).smul_const (EuclideanSpace.single j (1:ℝ) : SDEState d)
  have h2 : HasDerivAt (fun t : ℝ => (t * a) • (EuclideanSpace.single j (1:ℝ) : SDEState d))
      (a • EuclideanSpace.single j (1:ℝ)) t := by simpa using this
  exact h2.const_add _

/-- Stein step: `E[x_j ∂_j g(Y)] = s τ c E[∂_jj g(Y)]`. -/
theorem stein_step (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (M1 M2 : ℝ)
    (h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ M1) (h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M2)
    (s : ℝ) (z : SDEState d) (a : ℝ) (j : Fin d) :
    ∫ x, x j * fderiv ℝ g (z + a • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s.toNNReal * ∫ x, a * iteratedFDeriv ℝ 2 g (z + a • WithLp.toLp 2 x)
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc2 : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0)
  have hM2 : 0 ≤ M2 := (norm_nonneg _).trans (h2 0)
  refine stein_pi s.toNNReal j _ _ (fun x => ?_) (M1 + |a| * M2) (fun x => ?_) (fun x => ?_)
    (by fun_prop) (by fun_prop)
  · have hp := hasDerivAt_update_path z a x j (x j)
    have hc := (hd2 _).hasFDerivAt.comp_hasDerivAt (x j) hp
    have hcl := hc.clm_apply (hasDerivAt_const (x j) (EuclideanSpace.single j (1:ℝ) : SDEState d))
    refine hcl.congr_deriv ?_
    simp only [Function.update_eq_self, map_zero, add_zero, map_smul, smul_eq_mul,
      iteratedFDeriv_two_apply, Function.comp_apply]
    simp
  · have := (fderiv ℝ g (z + a • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
    rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
    have := h1 (z + a • WithLp.toLp 2 x)
    nlinarith [abs_nonneg a]
  · rw [abs_mul]
    have := abs_iteratedFDeriv_two_single_le g (z + a • WithLp.toLp 2 x) j
    have := h2 (z + a • WithLp.toLp 2 x)
    nlinarith [abs_nonneg a]


theorem heat_scalar (g : SDEState d → ℝ) (hg : ContDiff ℝ 2 g) (M1 M2 Λ : ℝ)
    (h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ M1) (h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M2)
    (hΛ : ∀ y, |∑ j : Fin d, iteratedFDeriv ℝ 2 g y
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]| ≤ Λ)
    (s : ℝ) (hs : 0 ≤ s) (c : ℝ) (z : SDEState d) :
    |∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z| ≤ c ^ 2 * s / 2 * Λ := by
  set P := Measure.pi (fun _ : Fin d => gaussianReal 0 s.toNNReal) with hP
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgc : Continuous g := hdiff.continuous
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hc2 : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0)
  let F : (Fin d → ℝ) → ℝ → ℝ := fun x τ =>
    c * ∑ j, x j * fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x) (EuclideanSpace.single j 1)
  have hFc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hFb : ∀ x τ, |F x τ| ≤ |c| * ∑ j, |x j| * M1 := by
    intro x τ
    simp only [F]
    rw [abs_mul]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    gcongr
    have := (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
    rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
    exact this.trans (h1 _)
  have hbint : Integrable (fun x : Fin d → ℝ => |c| * ∑ j, |x j| * M1) P :=
    (integrable_finsetSum _ fun j _ => ((integrable_coord s j).abs.mul_const M1)).const_mul _
  -- integrability of the increment
  have hdi : Integrable (fun x : Fin d → ℝ => g (z + c • WithLp.toLp 2 x) - g z) P := by
    refine Integrable.mono' hbint (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ftc_coords g hg z c x]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun τ => F x τ) (C := |c| * ∑ j, |x j| * M1) (fun τ _ => by
        rw [Real.norm_eq_abs]; exact hFb x τ)
    simpa [F] using this
  have hgi : Integrable (fun x : Fin d → ℝ => g (z + c • WithLp.toLp 2 x)) P := by
    have := hdi.add (integrable_const (g z))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  -- step 1
  have e1 : ∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z
      = ∫ x, (∫ τ in (0:ℝ)..1, F x τ) ∂P := by
    rw [integral_gaussInc s _ (by fun_prop)]
    rw [← hP]
    have : ∫ x, g (z + c • WithLp.toLp 2 x) ∂P - g z
        = ∫ x, (g (z + c • WithLp.toLp 2 x) - g z) ∂P := by
      rw [integral_sub hgi (integrable_const _)]; simp
    rw [this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => ftc_coords g hg z c x)
  -- step 2: Fubini
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have e2 : ∫ x, (∫ τ in (0:ℝ)..1, F x τ) ∂P = ∫ τ in (0:ℝ)..1, (∫ x, F x τ ∂P) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    refine Integrable.mono' (hbint.comp_fst _) hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hFb p.1 p.2
  -- step 3: Stein
  have e3 : ∀ τ : ℝ, ∫ x, F x τ ∂P = c * (s * ∫ x, (τ * c) * ∑ j, iteratedFDeriv ℝ 2 g
      (z + (τ * c) • WithLp.toLp 2 x) ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P) := by
    intro τ
    simp only [F]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => ?_)]
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ (fun j _ => ?_), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [stein_step g hg M1 M2 h1 h2 s z (τ * c) j, Real.coe_toNNReal _ hs]
      · refine Integrable.mono' (integrable_const (|τ * c| * M2)) (by fun_prop)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        gcongr
        exact (abs_iteratedFDeriv_two_single_le g _ j).trans (h2 _)
    · refine Integrable.mono' ((integrable_coord s j).abs.mul_const M1) (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      have := (fderiv ℝ g (z + (τ * c) • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single j (1:ℝ))
      rw [norm_single_one, mul_one, Real.norm_eq_abs] at this
      exact this.trans (h1 _)
  -- step 4: bound
  have e4 : ∀ τ ∈ Set.Ioc (0:ℝ) 1, ‖∫ x, F x τ ∂P‖ ≤ c ^ 2 * s * Λ * τ := by
    intro τ hτ
    rw [e3 τ, integral_const_mul]
    have hb : ‖∫ x, ∑ j, iteratedFDeriv ℝ 2 g (z + (τ * c) • WithLp.toLp 2 x)
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P‖ ≤ Λ := by
      refine (norm_integral_le_of_norm_le_const (C := Λ)
        (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]; exact hΛ _
    rw [Real.norm_eq_abs] at hb ⊢
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hτ.1]
    have : |c| * (s * (τ * |c| * |∫ x, ∑ j, iteratedFDeriv ℝ 2 g (z + (τ * c) • WithLp.toLp 2 x)
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] ∂P|))
        ≤ |c| * (s * (τ * |c| * Λ)) := by
      have : 0 ≤ τ * |c| := mul_nonneg hτ.1.le (abs_nonneg c)
      gcongr
    refine this.trans (le_of_eq ?_)
    rw [← sq_abs c]; ring
  rw [e1, e2, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun τ hτ => e4 τ hτ)
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 1)
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  simp; ring


theorem C2Bounded.bounds {b : SDEState d → SDEState d} (hb : C2Bounded b) :
    ∃ M, 0 ≤ M ∧ (∀ x, ‖fderiv ℝ b x‖ ≤ M) ∧ (∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ M) ∧
      ∀ u v, ‖b u - b v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨hcd, M, hM⟩ := hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  refine ⟨M, hM0, fun x => (hM x).1, fun x => (hM x).2, fun u v => ?_⟩
  have hdiff : Differentiable ℝ b := hcd.differentiable (by norm_num)
  have := lipschitzWith_of_nnnorm_fderiv_le (C := M.toNNReal) hdiff (fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM0]; exact (hM x).1)
  simpa [dist_eq_norm, Real.coe_toNNReal _ hM0] using this.dist_le_mul u v

theorem norm_lapVec_le {b : SDEState d → SDEState d} {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ M) (x : SDEState d) : ‖lapVec b x‖ ≤ d * M := by
  unfold lapVec
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j : Fin d, ‖iteratedFDeriv ℝ 2 b x ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]‖
      ≤ M := fun j => by
    have := (iteratedFDeriv ℝ 2 b x).le_opNorm ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_single_one, mul_one] at this
    exact this.trans (hM x)
  refine (Finset.sum_le_sum fun j _ => this j).trans ?_
  simp

theorem norm_lapVec_le_sqrt {b : SDEState d → SDEState d} (hb : C2Bounded b) (x : SDEState d) :
    ‖lapVec b x‖ ≤ Real.sqrt (lapNormSq b) := by
  obtain ⟨M, hM0, -, hM2, -⟩ := hb.bounds
  have hbdd : BddAbove (Set.range fun x => ‖lapVec b x‖ ^ 2) := by
    refine ⟨(d * M) ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lapVec_le hM2 y) 2
  have := le_ciSup hbdd x
  exact Real.le_sqrt_of_sq_le this

theorem integrable_comp_affine_gaussInc {b : SDEState d → SDEState d} (hb : C2Bounded b)
    (s c : ℝ) (z : SDEState d) :
    Integrable (fun ξ => b (z + c • ξ)) (gaussInc d s) := by
  obtain ⟨M, hM0, -, -, hL⟩ := hb.bounds
  have hcont : Continuous b := hb.1.continuous
  refine Integrable.mono' ((integrable_const ‖b z‖).add
    (((integrable_gaussInc_id (d := d) s).norm.const_mul (M * |c|))))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  have h := hL (z + c • ξ) z
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  simp only [Pi.add_apply]
  calc ‖b (z + c • ξ)‖ ≤ ‖b z‖ + ‖b (z + c • ξ) - b z‖ := by
        have := norm_add_le (b z) (b (z + c • ξ) - b z); simpa using this
    _ ≤ ‖b z‖ + M * (|c| * ‖ξ‖) := by gcongr
    _ = _ := by ring

/-- Gaussian heat bound, vector version: `|E b(z + cξ) − b(z)| ≤ (c² s/2) ‖Δb‖_∞`. -/
theorem gauss_heat_bound {d : ℕ} {b : SDEState d → SDEState d} (hb : C2Bounded b) (s : ℝ) (hs : 0 ≤ s)
    (c : ℝ) (z : SDEState d) :
    ‖∫ ξ, b (z + c • ξ) ∂gaussInc d s - b z‖ ≤ c ^ 2 * s / 2 * Real.sqrt (lapNormSq b) := by
  obtain ⟨M, hM0, hM1, hM2, -⟩ := hb.bounds
  set w := ∫ ξ, b (z + c • ξ) ∂gaussInc d s - b z with hw
  let L : SDEState d →L[ℝ] ℝ := innerSL ℝ w
  let g : SDEState d → ℝ := fun y => L (b y)
  have hg : ContDiff ℝ 2 g := L.contDiff.comp hb.1
  have hdiff : Differentiable ℝ b := hb.1.differentiable (by norm_num)
  have hL : ‖L‖ = ‖w‖ := innerSL_apply_norm ℝ w
  have h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ ‖w‖ * M := fun y => by
    have : fderiv ℝ g y = L.comp (fderiv ℝ b y) :=
      (L.hasFDerivAt.comp y (hdiff y).hasFDerivAt).fderiv
    rw [this, ← hL]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hM1 y) (norm_nonneg _))
  have hit : ∀ y, iteratedFDeriv ℝ 2 g y = L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 b y) :=
    fun y => L.iteratedFDeriv_comp_left hb.1.contDiffAt le_rfl
  have h2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ ‖w‖ * M := fun y => by
    rw [hit y, ← hL]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hM2 y) (norm_nonneg _))
  have hΛ : ∀ y, |∑ j : Fin d, iteratedFDeriv ℝ 2 g y
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]| ≤ ‖w‖ * Real.sqrt (lapNormSq b) := by
    intro y
    simp only [hit y, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [← map_sum]
    change |inner ℝ w (lapVec b y)| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_lapVec_le_sqrt hb y) (norm_nonneg _)
  have hs' := heat_scalar g hg _ _ _ h1 h2 hΛ s hs c z
  have hint := integrable_comp_affine_gaussInc hb s c z
  have e : ∫ ξ, g (z + c • ξ) ∂gaussInc d s - g z = ‖w‖ ^ 2 := by
    simp only [g, L, innerSL_apply_apply]
    rw [integral_inner hint, ← inner_sub_right, ← hw, real_inner_self_eq_norm_sq]
  rw [e, abs_of_nonneg (sq_nonneg _)] at hs'
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖w‖ * ‖w‖ ≤ ‖w‖ * (c ^ 2 * s / 2 * Real.sqrt (lapNormSq b)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

end


theorem lapNormSq_nonneg {d : ℕ} (b : SDEState d → SDEState d) : 0 ≤ lapNormSq b :=
  Real.iSup_nonneg fun _ => sq_nonneg _

theorem integrable_norm_affine_sq_gaussInc {d : ℕ} (s : ℝ) (y : SDEState d) (c : ℝ) :
    Integrable (fun ξ : SDEState d => ‖y + c • ξ‖ ^ 2) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_const (2 * ‖y‖ ^ 2)).add
    ((integrable_norm_sq_gaussInc (d := d) s).const_mul (2 * c ^ 2))) (by fun_prop)
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, norm_pow, norm_norm]
  have := norm_add_le y (c • ξ)
  rw [norm_smul, Real.norm_eq_abs] at this
  have h0 : 0 ≤ ‖y + c • ξ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - |c| * ‖ξ‖), sq_abs c, abs_nonneg c, norm_nonneg ξ, norm_nonneg y]

/-- One coarse step versus two fine steps: the error after the step depends only on the first fine
increment `ζ`, and its second moment contracts up to an `h³` term. -/
theorem confl_one_step {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2) (x y : SDEState d) :
    Integrable (fun ζ => ‖(y + h • b y) - (x + (h / 2) • b x)
        - (h / 2) • b (x + (h / 2) • b x + σ • ζ)‖ ^ 2) (gaussInc d (h / 2)) ∧
    ∫ ζ, ‖(y + h • b y) - (x + (h / 2) • b x) - (h / 2) • b (x + (h / 2) • b x + σ • ζ)‖ ^ 2
        ∂gaussInc d (h / 2)
      ≤ (1 - α * h / 2) * ‖y - x‖ ^ 2 + h ^ 3 * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * ‖b x‖ ^ 2
          + σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8) := by
  set u := x + (h / 2) • b x with hu
  set A := (y + h • b y) - (x + h • b x) with hA
  set Λ := Real.sqrt (lapNormSq b) with hΛ
  have hΛ2 : Λ ^ 2 = lapNormSq b := Real.sq_sqrt (lapNormSq_nonneg b)
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  have hL2 : 0 < L ^ 2 := by
    rcases (sq_nonneg L).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at hhα; linarith
    · exact h0
  have hhL : h * L ^ 2 ≤ α := by rwa [le_div_iff₀ hL2] at hhα
  set D : SDEState d → SDEState d := fun ζ => b x - b (u + σ • ζ) with hD
  have he : ∀ ζ : SDEState d, (y + h • b y) - u - (h / 2) • b (u + σ • ζ)
      = A + (h / 2) • D ζ := by
    intro ζ; rw [hA, hu, smul_sub]
    have : h • b x = (h / 2) • b x + (h / 2) • b x := by rw [← add_smul]; ring_nf
    rw [this]; abel
  have hv : ∀ ζ : SDEState d, x - (u + σ • ζ) = (-(h / 2) • b x) + (-σ) • ζ := by
    intro ζ; rw [hu, neg_smul, neg_smul]; abel
  have hDb : ∀ ζ, ‖D ζ‖ ^ 2 ≤ L ^ 2 * ‖(-(h / 2) • b x) + (-σ) • ζ‖ ^ 2 := by
    intro ζ
    have h1 := hLip x (u + σ • ζ)
    rw [hv] at h1
    calc ‖D ζ‖ ^ 2 ≤ (L * ‖(-(h / 2) • b x) + (-σ) • ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  have hbu := integrable_comp_affine_gaussInc hb2 (h / 2) σ u
  have iD : Integrable D (gaussInc d (h / 2)) := (integrable_const (b x)).sub hbu
  have iD2 : Integrable (fun ζ => ‖D ζ‖ ^ 2) (gaussInc d (h / 2)) := by
    refine Integrable.mono' ((integrable_norm_affine_sq_gaussInc (h / 2) (-(h / 2) • b x)
      (-σ)).const_mul (L ^ 2)) ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · exact (iD.norm.aestronglyMeasurable.pow 2)
    · simp only [norm_pow, norm_norm]; exact hDb ζ
  have iAD : Integrable (fun ζ => inner ℝ A (D ζ)) (gaussInc d (h / 2)) := iD.const_inner A
  have hexp : ∀ ζ, ‖A + (h / 2) • D ζ‖ ^ 2
      = ‖A‖ ^ 2 + h * inner ℝ A (D ζ) + h ^ 2 / 4 * ‖D ζ‖ ^ 2 := by
    intro ζ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [he, hexp]
  refine ⟨((integrable_const _).add (iAD.const_mul h)).add (iD2.const_mul _), ?_⟩
  rw [integral_add (by fun_prop) (iD2.const_mul _), integral_add (integrable_const _)
    (iAD.const_mul _), integral_const_mul, integral_const_mul, integral_const, integral_inner iD]
  simp only [probReal_univ, one_smul]
  -- bounds
  have hDint : ‖∫ ζ, D ζ ∂gaussInc d (h / 2)‖ ≤ h / 2 * (|L| * ‖b x‖ + σ ^ 2 * Λ / 2) := by
    have e1 : ∫ ζ, D ζ ∂gaussInc d (h / 2)
        = (b x - b u) - (∫ ζ, b (u + σ • ζ) ∂gaussInc d (h / 2) - b u) := by
      rw [hD, integral_sub (integrable_const _) hbu, integral_const]; simp
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖b x - b u‖ ≤ |L| * (h / 2 * ‖b x‖) := by
      refine (hLip x u).trans ?_
      have : x - u = -((h / 2) • b x) := by rw [hu]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h / 2)]
      exact mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
    have h2 := gauss_heat_bound hb2 (h / 2) (by linarith) σ u
    rw [← hΛ] at h2
    nlinarith
  have hD2int : ∫ ζ, ‖D ζ‖ ^ 2 ∂gaussInc d (h / 2)
      ≤ L ^ 2 * (h ^ 2 / 4 * ‖b x‖ ^ 2 + σ ^ 2 * (d * (h / 2))) := by
    refine (integral_mono iD2 ((integrable_norm_affine_sq_gaussInc (h / 2) (-(h / 2) • b x)
      (-σ)).const_mul (L ^ 2)) hDb).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_norm_add_sq_gaussInc (h / 2) (by linarith), norm_smul,
      Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, neg_sq]
    ring
  have hAb : ‖A‖ ^ 2 ≤ (1 - α * h) * ‖y - x‖ ^ 2 := by
    have := drift_step_contract b h hLip hC hh.le y x
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  set a := ‖A‖
  set K := h / 2 * (|L| * ‖b x‖ + σ ^ 2 * Λ / 2)
  have hin : h * inner ℝ A (∫ ζ, D ζ ∂gaussInc d (h / 2)) ≤ h * (a * K) := by
    refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_) hh.le
    exact mul_le_mul_of_nonneg_left hDint (norm_nonneg _)
  have hyoung : h * (a * K) ≤ α * h / 2 * a ^ 2 + h * K ^ 2 / (2 * α) := by
    have : 0 ≤ h * (α * a - K) ^ 2 / (2 * α) := by positivity
    have e : h * (α * a - K) ^ 2 / (2 * α) = α * h / 2 * a ^ 2 + h * K ^ 2 / (2 * α) - h * (a * K) := by
      field_simp; ring
    linarith
  have hK2 : K ^ 2 ≤ h ^ 2 / 4 * (2 * L ^ 2 * ‖b x‖ ^ 2 + σ ^ 4 * Λ ^ 2 / 2) := by
    have : (|L| * ‖b x‖ + σ ^ 2 * Λ / 2) ^ 2 ≤ 2 * L ^ 2 * ‖b x‖ ^ 2 + σ ^ 4 * Λ ^ 2 / 2 := by
      nlinarith [sq_nonneg (|L| * ‖b x‖ - σ ^ 2 * Λ / 2), sq_abs L]
    calc K ^ 2 = h ^ 2 / 4 * (|L| * ‖b x‖ + σ ^ 2 * Λ / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hKt : h * K ^ 2 / (2 * α) ≤ h ^ 3 * (L ^ 2 / (4 * α) * ‖b x‖ ^ 2 + σ ^ 4 * lapNormSq b / (16 * α)) := by
    rw [← hΛ2]
    calc h * K ^ 2 / (2 * α) ≤ h * (h ^ 2 / 4 * (2 * L ^ 2 * ‖b x‖ ^ 2 + σ ^ 4 * Λ ^ 2 / 2)) / (2 * α) := by
          gcongr
      _ = _ := by field_simp; ring
  have hfin : a ^ 2 + α * h / 2 * a ^ 2 ≤ (1 - α * h / 2) * ‖y - x‖ ^ 2 := by
    have h1 : (1 + α * h / 2) * a ^ 2 ≤ (1 + α * h / 2) * ((1 - α * h) * ‖y - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hAb (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (α * h)) (sq_nonneg ‖y - x‖)]
  have := mul_le_mul_of_nonneg_left hD2int (by positivity : (0:ℝ) ≤ h ^ 2 / 4)
  nlinarith


/-- The pair-sum noise: coarse increments are sums of two consecutive fine increments. -/
theorem pair_splice {E : Type*} [Add E] (n : ℕ) (z z' : ℕ → E) (k : ℕ) (hk : k < n) :
    splice (2 * n) z z' (2 * k) + splice (2 * n) z z' (2 * k + 1) = z (2 * k) + z (2 * k + 1) := by
  simp [splice, show 2 * k < 2 * n by omega, show 2 * k + 1 < 2 * n by omega]

section multi
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- The confluence weight `β(x)`. -/
noncomputable def betaC (b : SDEState d → SDEState d) (L α σ h : ℝ) (x : SDEState d) : ℝ :=
  (L ^ 2 / (4 * α) + h * L ^ 2 / 16) * ‖b x‖ ^ 2 + σ ^ 4 * lapNormSq b / (16 * α)
    + L ^ 2 * σ ^ 2 * d / 8

theorem confl_one_step_lintegral
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2) (x y : SDEState d) :
    ∫⁻ ζ, ENNReal.ofReal (‖(y + h • b y) - (x + (h / 2) • b x)
        - (h / 2) • b (x + (h / 2) • b x + σ • ζ)‖ ^ 2) ∂gaussInc d (h / 2)
      ≤ ENNReal.ofReal ((1 - α * h / 2) * ‖y - x‖ ^ 2 + h ^ 3 * betaC b L α σ h x) := by
  obtain ⟨hi, hle⟩ := confl_one_step (σ := σ) hLip hC hα hb2 hh hhα x y
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by unfold betaC; linarith)

theorem confl_step
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2) (x : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ∫⁻ z, ENNReal.ofReal ((1 - α * h / 2) * ‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
          - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2
          + h ^ 3 * betaC b L α σ h (eulerSeq b σ (h / 2) x z (2 * n))) ∂noiseLaw d (h / 2) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hbm := hbc.measurable
  have hpair : Measurable (fun z : ℕ → SDEState d => fun k => z (2 * k) + z (2 * k + 1)) :=
    measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)
  have hF : Measurable (fun z : ℕ → SDEState d =>
      ENNReal.ofReal (‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (((((measurable_eulerSeq_z b σ h hbm x (n + 1)).comp
      hpair).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2)
  unfold noiseLaw at *
  rw [lintegral_splice _ (2 * n) _ hF]
  refine lintegral_mono fun z => ?_
  set y0 := eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n with hy0
  set x0 := eulerSeq b σ (h / 2) x z (2 * n) with hx0
  have key : ∀ z' : ℕ → SDEState d,
      eulerSeq b σ h x (fun k => splice (2 * n) z z' (2 * k) + splice (2 * n) z z' (2 * k + 1)) (n + 1)
        - eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * (n + 1))
      = (y0 + h • b y0) - (x0 + (h / 2) • b x0) - (h / 2) • b (x0 + (h / 2) • b x0 + σ • z' 0) := by
    intro z'
    have e1 : eulerSeq b σ h x (fun k => splice (2 * n) z z' (2 * k) + splice (2 * n) z z' (2 * k + 1)) n
        = y0 := eulerSeq_congr b σ h x _ _ n (fun k hk => pair_splice n z z' k hk)
    have e2 : eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * n) = x0 :=
      eulerSeq_splice_le b σ (h / 2) x (2 * n) z z' (2 * n) le_rfl
    have s0 : splice (2 * n) z z' (2 * n) = z' 0 := by simp [splice]
    have s1 : splice (2 * n) z z' (2 * n + 1) = z' 1 := by simp [splice]
    rw [eulerSeq_succ, e1, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, eulerSeq_succ, eulerSeq_succ,
      e2, s0, s1]
    simp only [smul_add]
    abel
  simp_rw [key]
  rw [lintegral_eval_zero _ (fun ζ => ENNReal.ofReal (‖(y0 + h • b y0) - (x0 + (h / 2) • b x0)
      - (h / 2) • b (x0 + (h / 2) • b x0 + σ • ζ)‖ ^ 2)) (by fun_prop)]
  have := confl_one_step_lintegral (σ := σ) hLip hC hα hb2 hh hhα x0 y0
  exact this

theorem betaC_integral_le
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h) (hhα : h ≤ α / L ^ 2) (x xs : SDEState d) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (betaC b L α σ h (eulerSeq b σ (h / 2) x z k)) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8)) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hbm := hbc.measurable
  have hL2 : 0 < L ^ 2 := by
    rcases (sq_nonneg L).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at hhα; linarith
    · exact h0
  set c1 := L ^ 2 / (4 * α) + h * L ^ 2 / 16 with hc1
  set c0 := σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8 with hc0
  have hc10 : 0 ≤ c1 := by positivity
  have hmom := eulerSeq_moment b σ (h / 2) hLip hC hα hαL (by linarith)
    (by rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hL2] at hhα; nlinarith) x xs k
  have hpt : ∀ z : ℕ → SDEState d, ENNReal.ofReal (betaC b L α σ h (eulerSeq b σ (h / 2) x z k))
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0)
        + ENNReal.ofReal (c1 * (2 * L ^ 2)) * ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by
      have : 0 ≤ lapNormSq b := lapNormSq_nonneg b
      positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set X := eulerSeq b σ (h / 2) x z k
    have hb : ‖b X‖ ^ 2 ≤ 2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 * ‖X - xs‖ ^ 2 := by
      have h1 := hLip X xs
      have h2 : ‖b X‖ ≤ ‖b xs‖ + L * ‖X - xs‖ := by
        have := norm_le_insert' (b X) (b xs)
        linarith [norm_sub_rev (b X) (b xs)]
      have h3 : 0 ≤ L * ‖X - xs‖ := (norm_nonneg _).trans h1
      nlinarith [sq_nonneg (‖b xs‖ - L * ‖X - xs‖), norm_nonneg (b X), norm_nonneg (b xs)]
    unfold betaC
    rw [← hc1, hc0]
    nlinarith [mul_le_mul_of_nonneg_left hb hc10]
  have hmX : Measurable fun z => ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_eulerSeq_z b σ (h / 2) hbm x k).sub measurable_const).norm).pow_const 2)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmX]
  have hmom' : ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
      ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
        ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by gcongr
  refine hmom'.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by
      have : 0 ≤ lapNormSq b := lapNormSq_nonneg b
      positivity) (by
      have : 0 ≤ ‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k := by
        refine mul_nonneg (sq_nonneg _) (pow_nonneg ?_ _)
        rw [le_div_iff₀ hL2] at hhα; nlinarith
      positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : (1 - α * (h / 2) / 2) ^ k ≤ 1 := by
    refine pow_le_one₀ ?_ (by nlinarith)
    rw [le_div_iff₀ hL2] at hhα; nlinarith
  have : ‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k ≤ ‖x - xs‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hq
  nlinarith [mul_nonneg hc10 hL2.le]

/-- Discrete confluence (H₂ with `𝔞 = 2`) on the canonical noise space. -/
theorem confluence_canonical_aux
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2)
    (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
        - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (2 * h ^ 2 / α * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b xs‖ ^ 2
          + 2 * L ^ 2 * (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hbm := hbc.measurable
  have hL2 : 0 < L ^ 2 := by
    rcases (sq_nonneg L).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at hhα; linarith
    · exact h0
  set Bb := (L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b xs‖ ^ 2
          + 2 * L ^ 2 * (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8) with hBb
  have hB0 : 0 ≤ Bb := by
    have : 0 ≤ lapNormSq b := lapNormSq_nonneg b
    positivity
  have hρ : 0 ≤ 1 - α * h / 2 := by rw [le_div_iff₀ hL2] at hhα; nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    refine (confl_step (σ := σ) hLip hC hα hb2 hh hhα x n).trans ?_
    have hm1 : Measurable (fun z : ℕ → SDEState d => ENNReal.ofReal ((1 - α * h / 2) *
        ‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
          - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)) := by
      have hpair : Measurable (fun z : ℕ → SDEState d => fun k => z (2 * k) + z (2 * k + 1)) :=
        measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)
      exact ENNReal.measurable_ofReal.comp ((((((measurable_eulerSeq_z b σ h hbm x n).comp
        hpair).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2).const_mul _)
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal ((1 - α * h / 2) *
          ‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
            - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)
          + ENNReal.ofReal (h ^ 3) * ENNReal.ofReal (betaC b L α σ h
              (eulerSeq b σ (h / 2) x z (2 * n)))) ∂noiseLaw d (h / 2) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (
          ‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
            - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
          + ENNReal.ofReal (h ^ 3) * ∫⁻ z, ENNReal.ofReal (betaC b L α σ h
              (eulerSeq b σ (h / 2) x z (2 * n))) ∂noiseLaw d (h / 2) := by
          rw [lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul hρ]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (2 * h ^ 2 / α * Bb)
          + ENNReal.ofReal (h ^ 3) * ENNReal.ofReal Bb := by
          gcongr
          exact betaC_integral_le (σ := σ) hLip hC hα hαL hh hhα x xs (2 * n)
      _ = ENNReal.ofReal (2 * h ^ 2 / α * Bb) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring

end multi


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

theorem solution {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2)
    (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
        - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (2 * h ^ 2 / α * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b xs‖ ^ 2
          + 2 * L ^ 2 * (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))) :=
  confluence_canonical_aux hLip hC hα hαL hb2 hh hhα x xs n

