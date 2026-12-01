-- Prove2me | solution 1 for MLLangevin.ConvexA2.level_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:36:16.212839+00:00
-- url     : https://prove2.me/submissions/53050125-ca88-4730-88da-afb576cc5d77

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_0f.hex_4c.Def_MLLangevin_ConvexA2_Setting
import Theorems.hex_68.hex_56.Thm_MLLangevin_ConvexA2_confluence_canonical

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
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section cs
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_mul_of_sq {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) : Integrable (fun x => a x * b x) μ := by
  refine Integrable.mono' ((ha2.add hb2).div_const 2) (ha.mul hb)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]

theorem abs_integral_mul_le_sqrt {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hma : MemLp (fun x => |a x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |a x|) ha.norm).2 (by simpa using ha2)
  have hmb : MemLp (fun x => |b x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |b x|) hb.norm).2 (by simpa using hb2)
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (a x))
    (Filter.Eventually.of_forall fun x => abs_nonneg (b x)) hma hmb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at this
  refine (abs_integral_le_integral_abs).trans ?_
  simpa [abs_mul] using this

theorem integrable_of_sq [IsFiniteMeasure μ] {a : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) : Integrable a μ := by
  refine Integrable.mono' ((ha2.add (integrable_const 1)).div_const 2) ha
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - 1), sq_abs (a x)]

/-- Covariance bound: `|E[ag] − E[a]E[g]| ≤ ‖a‖₂ ‖B‖₂` whenever `|g − c| ≤ B`. -/
theorem abs_cov_le [IsProbabilityMeasure μ] {a g B : Ω → ℝ} (c : ℝ)
    (ha : AEStronglyMeasurable a μ) (hg : AEStronglyMeasurable g μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hB2 : Integrable (fun x => B x ^ 2) μ)
    (hgB : ∀ x, |g x - c| ≤ B x) :
    |∫ x, a x * g x ∂μ - (∫ x, a x ∂μ) * ∫ x, g x ∂μ|
      ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  have hai := integrable_of_sq ha ha2
  have hgi := integrable_of_sq hg hg2
  set m := ∫ x, a x ∂μ
  have e : ∫ x, a x * g x ∂μ - m * ∫ x, g x ∂μ = ∫ x, (a x - m) * (g x - c) ∂μ := by
    have : ∀ x, (a x - m) * (g x - c) = a x * g x - c * a x - m * g x + m * c := fun x => by ring
    simp_rw [this]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const]
    · simp; ring
    all_goals first
      | exact integrable_mul_of_sq ha hg ha2 hg2
      | exact hai.const_mul _
      | exact hgi.const_mul _
      | exact integrable_const _
      | exact (integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)
      | exact ((integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)).sub (hgi.const_mul _)
  have ham2 : Integrable (fun x => (a x - m) ^ 2) μ := by
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    exact (ha2.sub (hai.const_mul _)).add (integrable_const _)
  have hgc2 : Integrable (fun x => (g x - c) ^ 2) μ := by
    have : ∀ x, (g x - c) ^ 2 = g x ^ 2 - 2 * c * g x + c ^ 2 := fun x => by ring
    simp_rw [this]
    exact (hg2.sub (hgi.const_mul _)).add (integrable_const _)
  rw [e]
  refine (abs_integral_mul_le_sqrt (ha.sub aestronglyMeasurable_const)
    (hg.sub aestronglyMeasurable_const) ham2 hgc2).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · show ∫ x, (a x - m) ^ 2 ∂μ ≤ ∫ x, a x ^ 2 ∂μ
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add (f := fun x => a x ^ 2 - 2 * m * a x) (g := fun _ => m ^ 2)
      (ha2.sub (hai.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => a x ^ 2) (g := fun x => 2 * m * a x) ha2 (hai.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg m]
  · show ∫ x, (g x - c) ^ 2 ∂μ ≤ ∫ x, B x ^ 2 ∂μ
    refine integral_mono hgc2 hB2 fun x => ?_
    have := hgB x
    have h0 : 0 ≤ B x := (abs_nonneg _).trans this
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2

theorem sum_dist_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (N m : ℕ) (hm : m < N) :
    ∑ n ∈ Finset.range N, g (max m n - min m n) ≤ 2 * ∑ k ∈ Finset.range N, g k := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm.le]
  have h1 : ∑ n ∈ Finset.Ico 0 m, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    rw [← Finset.range_eq_Ico]
    have : ∀ n ∈ Finset.range m, g (max m n - min m n) = g (m - n) := fun n hn => by
      rw [Finset.mem_range] at hn
      rw [max_eq_left hn.le, min_eq_right hn.le]
    rw [Finset.sum_congr rfl this, ← Finset.sum_range_reflect]
    have e2 : ∀ j ∈ Finset.range m, g (m - (m - 1 - j)) = g (j + 1) := fun j hj => by
      rw [Finset.mem_range] at hj; congr 1; omega
    rw [Finset.sum_congr rfl e2]
    calc ∑ j ∈ Finset.range m, g (j + 1) = ∑ k ∈ Finset.Ico 1 (m + 1), g k := by
          rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
      _ ≤ ∑ k ∈ Finset.range N, g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
          intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  have h2 : ∑ n ∈ Finset.Ico m N, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    have : ∀ n ∈ Finset.Ico m N, g (max m n - min m n) = g (n - m) := fun n hn => by
      rw [Finset.mem_Ico] at hn
      rw [max_eq_right hn.1, min_eq_left hn.1]
    rw [Finset.sum_congr rfl this, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  have e : ∑ k ∈ Finset.Ico 0 N, g k = ∑ k ∈ Finset.range N, g k := by rw [Finset.range_eq_Ico]
  linarith

/-- Variance of a weighted sum with covariances controlled by a function of the lag. -/
theorem var_wsum_le [IsProbabilityMeasure μ] (N : ℕ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, AEStronglyMeasurable (D n) μ) (hD2 : ∀ n, Integrable (fun x => D n x ^ 2) μ)
    (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) (g : ℕ → ℝ)
    (hg0 : ∀ k, 0 ≤ g k)
    (hcov : ∀ m n, m ≤ n → |∫ x, D m x * D n x ∂μ - (∫ x, D m x ∂μ) * ∫ x, D n x ∂μ| ≤ g (n - m)) :
    ∫ x, (∑ n ∈ Finset.range N, w n * D n x
        - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ) ^ 2 ∂μ
      ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * ∑ k ∈ Finset.range N, g k := by
  have hDi : ∀ n, Integrable (D n) μ := fun n => integrable_of_sq (hD n) (hD2 n)
  set m : ℕ → ℝ := fun n => ∫ x, D n x ∂μ
  set Dc : ℕ → Ω → ℝ := fun n x => D n x - m n
  have hDc : ∀ n, AEStronglyMeasurable (Dc n) μ := fun n => (hD n).sub aestronglyMeasurable_const
  have hDc2 : ∀ n, Integrable (fun x => Dc n x ^ 2) μ := fun n => by
    have : ∀ x, Dc n x ^ 2 = D n x ^ 2 - 2 * m n * D n x + m n ^ 2 := fun x => by
      simp only [Dc]; ring
    simp_rw [this]
    exact ((hD2 n).sub ((hDi n).const_mul _)).add (integrable_const _)
  have e0 : ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ = ∑ n ∈ Finset.range N, w n * m n := by
    rw [integral_finsetSum _ fun n _ => (hDi n).const_mul _]
    exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  have e1 : ∀ x, ∑ n ∈ Finset.range N, w n * D n x - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ
      = ∑ n ∈ Finset.range N, w n * Dc n x := fun x => by
    rw [e0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [Dc]; ring
  simp_rw [e1, sq, Finset.sum_mul_sum]
  have hprod : ∀ i j, Integrable (fun x => Dc i x * Dc j x) μ := fun i j =>
    integrable_mul_of_sq (hDc i) (hDc j) (hDc2 i) (hDc2 j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
  have hcv : ∀ i j, ∫ x, Dc i x * Dc j x ∂μ ≤ g (max i j - min i j) := by
    intro i j
    have e : ∫ x, Dc i x * Dc j x ∂μ = ∫ x, D i x * D j x ∂μ - m i * m j := by
      have : ∀ x, Dc i x * Dc j x = D i x * D j x - m j * D i x - m i * D j x + m i * m j :=
        fun x => by simp only [Dc]; ring
      simp_rw [this]
      have hij := integrable_mul_of_sq (hD i) (hD j) (hD2 i) (hD2 j)
      rw [integral_add (f := fun x => D i x * D j x - m j * D i x - m i * D j x)
        (g := fun _ => m i * m j)
        (((hij.sub ((hDi i).const_mul _)).sub ((hDi j).const_mul _))) (integrable_const _),
        integral_sub (f := fun x => D i x * D j x - m j * D i x) (g := fun x => m i * D j x)
        (hij.sub ((hDi i).const_mul _)) ((hDi j).const_mul _),
        integral_sub (f := fun x => D i x * D j x) (g := fun x => m j * D i x)
        hij ((hDi i).const_mul _), integral_const_mul, integral_const_mul,
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, m]; ring
    rw [e]
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij, min_eq_left hij]
      exact (le_abs_self _).trans (hcov i j hij)
    · rw [max_eq_left hij, min_eq_right hij]
      have := hcov j i hij
      rw [mul_comm (m i)]
      have e' : ∫ x, D i x * D j x ∂μ = ∫ x, D j x * D i x ∂μ := by
        congr 1; funext x; ring
      rw [e']
      exact (le_abs_self _).trans this
  calc ∑ i ∈ Finset.range N, ∫ x, ∑ j ∈ Finset.range N, w i * Dc i x * (w j * Dc j x) ∂μ
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * w j * ∫ x, Dc i x * Dc j x ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ =>
          ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * η * g (max i j - min i j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hgij : 0 ≤ g (max i j - min i j) := hg0 _
        calc w i * w j * ∫ x, Dc i x * Dc j x ∂μ ≤ w i * w j * g (max i j - min i j) :=
              mul_le_mul_of_nonneg_left (hcv i j) (mul_nonneg (hw0 i) (hw0 j))
          _ ≤ w i * η * g (max i j - min i j) := by
              gcongr
              · exact hw0 i
              · exact hwη j
    _ = ∑ i ∈ Finset.range N, w i * η * ∑ j ∈ Finset.range N, g (max i j - min i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N, w i * η * (2 * ∑ k ∈ Finset.range N, g k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hη : 0 ≤ η := (hw0 i).trans (hwη i)
        exact mul_le_mul_of_nonneg_left (sum_dist_le g hg0 N i (Finset.mem_range.1 hi))
          (mul_nonneg (hw0 i) hη)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end cs

section markov
variable {E S : Type*} [MeasurableSpace E] (μ : Measure E)
  [IsProbabilityMeasure μ]

/-- Markov property in covariance form on the canonical product space. -/
theorem integral_markov (M : ℕ) (Sm Sn : (ℕ → E) → S) (Ψ : S → (ℕ → E) → S)
    (hSm : ∀ z z', Sm (splice M z z') = Sm z) (hSn : ∀ z z', Sn (splice M z z') = Ψ (Sm z) z')
    (F G : S → ℝ) (hFG : Integrable (fun z => F (Sm z) * G (Sn z)) (Measure.infinitePi fun _ => μ))
    (hG : Integrable (fun z => G (Sn z)) (Measure.infinitePi fun _ => μ)) :
    (∫ z, F (Sm z) * G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, F (Sm z) * ∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ)
          ∂(Measure.infinitePi fun _ => μ)) ∧
    (∫ z, G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, (∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ))
          ∂(Measure.infinitePi fun _ => μ)) := by
  constructor
  · rw [integral_splice μ M _ hFG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSm, hSn]
    exact integral_const_mul _ _
  · rw [integral_splice μ M _ hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSn]

end markov

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integrable_and_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ M := by
  refine ⟨⟨hg, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2
    (lt_of_le_of_lt hM ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hg]
  calc (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal ≤ (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    _ = M := ENNReal.toReal_ofReal hM0

section ell
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Second moment of the Euler chain around `x₀`, as an integrable function with explicit bound. -/
theorem eulerSeq_sq_moment (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x z n - x₀‖ ^ 2) (noiseLaw d h) ∧
    ∫ z, ‖eulerSeq b σ h x z n - x₀‖ ^ 2 ∂noiseLaw d h
      ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have hq1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith)
  have hm := eulerSeq_moment b σ h hLip hC hα hαL hh hhα x x₀ n
  have hM0 : 0 ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
    positivity
  refine integrable_and_le_of_lintegral ?_ (fun _ => sq_nonneg _) hM0 (hm.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · exact ((((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm).pow_const 2).aestronglyMeasurable
  · have := mul_le_of_le_one_right (sq_nonneg ‖x - x₀‖) hq1
    linarith

theorem eulerSeq_dist_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖
      ≤ Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have h2 : 2 * α * h ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hhα
    have : α ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hρ : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by nlinarith [sq_nonneg (h * L)]
  have hpow : Real.sqrt ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k)
      = Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hρ]
  have := eulerSeq_contract b σ h hLip hC hα.le hαL hh.le x y z k
  rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (pow_nonneg hρ k), Real.sqrt_sq (norm_nonneg _), hpow] at this
  exact this

/-- Lipschitz test functions of the Euler chain are integrable. -/
theorem integrable_lip_eulerSeq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ h x z n)) (noiseLaw d h) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hm := (eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x x n).1
  have hn : Integrable (fun z => ‖eulerSeq b σ h x z n - x‖) (noiseLaw d h) :=
    integrable_of_sq (((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm.aestronglyMeasurable)
      (by simpa using hm)
  refine Integrable.mono' ((integrable_const |f x|).add (hn.const_mul K))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h hbm x n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := hf.dist_le_mul (eulerSeq b σ h x z n) x
  rw [Real.dist_eq, dist_eq_norm] at this
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (f (eulerSeq b σ h x z n)) (f x)
  linarith

/-- Weak contraction: `|E f(X^x_k) − E f(X^y_k)| ≤ [f] q^k |x − y|`. -/
theorem abs_integral_lip_eulerSeq_sub_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x y : SDEState d) (k : ℕ) :
    |∫ z, f (eulerSeq b σ h x z k) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h y z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  rw [← integral_sub (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x k)
    (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf y k)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := fun z => by
    have h1 := hf.dist_le_mul (eulerSeq b σ h x z k) (eulerSeq b σ h y z k)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := eulerSeq_dist_le (σ := σ) hLip hC hα hαL hh hhα x y z k
    calc _ ≤ K * ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖ := h1
      _ ≤ K * (Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h2 K.2
      _ = _ := by ring
  calc ∫ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)| ∂noiseLaw d h
      ≤ ∫ z, K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = _ := by simp

theorem integral_norm_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have := abs_integral_mul_le_sqrt (a := fun x => |g x|) (b := fun _ => (1 : ℝ)) hg.norm
    aestronglyMeasurable_const (by simpa using hg2) (by simp)
  simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.sqrt_one] at this
  exact (le_abs_self _).trans this

/-- Markov property for the Euler chain, integral form. -/

theorem lip_shift_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) (j k : ℕ) :
    |∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2)
  set φ : SDEState d → ℝ := fun y => ∫ z', f (eulerSeq b σ h y z' k) ∂noiseLaw d h with hφ
  have hjoint : Measurable (fun p : (ℕ → SDEState d) × (ℕ → SDEState d) =>
      f (eulerSeq b σ h (eulerSeq b σ h x₀ p.1 j) p.2 k)) :=
    hf.continuous.measurable.comp ((measurable_eulerSeq b σ h hbm k).comp
      (((measurable_eulerSeq_z b σ h hbm x₀ j).comp measurable_fst).prodMk measurable_snd))
  have hφm : StronglyMeasurable (fun z => φ (eulerSeq b σ h x₀ z j)) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  have e1 : ∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h
      = ∫ z, φ (eulerSeq b σ h x₀ z j) ∂noiseLaw d h := by
    unfold noiseLaw
    rw [integral_splice _ j _ (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x₀ (j + k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hφ, eulerSeq_splice_add]
    rfl
  have hmom := eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x₀ x₀ j
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hmom
  have hnm : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    ((measurable_eulerSeq_z b σ h hbm x₀ j).sub measurable_const).norm.aestronglyMeasurable
  have hn1 : Integrable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    integrable_of_sq hnm (by simpa using hmom.1)
  have hbd : ∀ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ≤ K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ :=
    fun z => abs_integral_lip_eulerSeq_sub_le hLip hC hα hαL hh hhα hf _ _ k
  have hφi : Integrable (fun z => φ (eulerSeq b σ h x₀ z j)) (noiseLaw d h) := by
    refine Integrable.mono' ((integrable_const |φ x₀|).add (hn1.const_mul (K * q ^ k)))
      hφm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have := abs_sub_abs_le_abs_sub (φ (eulerSeq b σ h x₀ z j)) (φ x₀)
    linarith [hbd z]
  rw [e1, show ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h = φ x₀ from rfl,
    show φ x₀ = ∫ _z, φ x₀ ∂noiseLaw d h by simp, ← integral_sub hφi (integrable_const _)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ∂noiseLaw d h
      ≤ ∫ z, K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hn1.const_mul _) (Filter.Eventually.of_forall hbd)
    _ = K * q ^ k * ∫ z, |‖eulerSeq b σ h x₀ z j - x₀‖| ∂noiseLaw d h := by
        rw [integral_const_mul]; simp
    _ ≤ K * q ^ k * Real.sqrt (∫ z, ‖eulerSeq b σ h x₀ z j - x₀‖ ^ 2 ∂noiseLaw d h) := by
        gcongr
        exact integral_norm_le_sqrt hnm hmom.1
    _ ≤ _ := by
        gcongr
        exact hmom.2

/-- Existence of `ℓ_h = lim_n E f(X̄^h_n)` with a geometric rate. -/
theorem ell_exists (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  set m : ℕ → ℝ := fun k => ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h with hm
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  set C := (K : ℝ) * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    rw [le_div_iff₀ (by positivity)] at hhα
    nlinarith [mul_pos hα hh]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hshift : ∀ j k, |m (j + k) - m k| ≤ C * q ^ k := fun j k => by
    have := lip_shift_le (σ := σ) hLip hC hα hαL hh hhα hf x₀ j k
    simp only [hm]
    calc _ ≤ _ := this
      _ = C * q ^ k := by ring
  have hcauchy : CauchySeq m := by
    refine cauchySeq_of_le_geometric q C hq1 fun n => ?_
    rw [Real.dist_eq, abs_sub_comm, add_comm n 1]
    exact hshift 1 n
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ℓ, fun k => ?_⟩
  have hlim : Filter.Tendsto (fun j => |m (j + k) - m k|) Filter.atTop (nhds |ℓ - m k|) :=
    ((hℓ.comp (Filter.tendsto_add_atTop_nat k)).sub_const _).abs
  have := le_of_tendsto' hlim fun j => hshift j k
  rw [abs_sub_comm] at this
  calc |m k - ℓ| ≤ C * q ^ k := this
    _ = _ := by ring

end ell

theorem euler_weak_limit {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) :=
  ell_exists hLip hC hα hαL hh hhα hf x₀

end

section


theorem geom_sum_exp_le (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-x * j) ≤ (1 + x) / x := by
  set q := Real.exp (-x) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have e : ∀ j : ℕ, Real.exp (-x * j) = q ^ j := fun j => by
    rw [hq, ← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  rw [geom_sum_eq hq1.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : q * Real.exp x = 1 := by rw [hq, ← Real.exp_add]; simp
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0.le N
  rw [div_le_div_iff₀ (by linarith) hx]
  nlinarith

theorem sum_min_exp_le (h a : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a) (hah : a * h ≤ 1)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, min h (Real.exp (-(a * h) * k)) ≤ (4 + 2 * Real.log (1 / h)) / a := by
  set K₀ := ⌈Real.log (1 / h) / (a * h)⌉₊ with hK
  have hah0 : 0 < a * h := mul_pos ha hh
  have hlog : Real.log (1 / h) / (a * h) ≤ K₀ := Nat.le_ceil _
  have hl0 : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hK1 : (K₀ : ℝ) < Real.log (1 / h) / (a * h) + 1 := Nat.ceil_lt_add_one (by positivity)
  -- termwise bound
  have hterm : ∀ k : ℕ, min h (Real.exp (-(a * h) * k))
      ≤ (if k < K₀ then h else 0) + h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by
    intro k
    by_cases hk : k < K₀
    · simp only [hk, if_true]
      have : 0 ≤ h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by positivity
      linarith [min_le_left h (Real.exp (-(a * h) * k))]
    · simp only [hk, if_false, zero_add]
      push Not at hk
      refine (min_le_right _ _).trans ?_
      have hk' : ((k - K₀ : ℕ) : ℝ) = k - K₀ := by rw [Nat.cast_sub hk]
      rw [hk']
      have hexp : Real.exp (-(a * h) * K₀) ≤ h := by
        have : Real.log (1 / h) ≤ a * h * K₀ := by
          rw [div_le_iff₀ hah0] at hlog; linarith
        calc Real.exp (-(a * h) * K₀) ≤ Real.exp (-Real.log (1 / h)) := by
              apply Real.exp_le_exp.2; linarith
          _ = h := by rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
      calc Real.exp (-(a * h) * k) = Real.exp (-(a * h) * K₀) * Real.exp (-(a * h) * (k - K₀)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ h * Real.exp (-(a * h) * (k - K₀)) := by gcongr
  calc ∑ k ∈ Finset.range N, min h (Real.exp (-(a * h) * k))
      ≤ ∑ k ∈ Finset.range N, ((if k < K₀ then h else 0)
          + h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ))) := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ ∑ k ∈ Finset.range (K₀ + N), (if k < K₀ then h else 0)
          + ∑ k ∈ Finset.range (K₀ + N), h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
        intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    _ = K₀ * h + h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) + h * K₀ := by
        rw [Finset.sum_range_add, Finset.sum_range_add, Finset.mul_sum]
        have e1 : ∑ k ∈ Finset.range K₀, (if k < K₀ then h else 0) = K₀ * h := by
          rw [Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)]; simp
        have e2 : ∑ k ∈ Finset.range N, (if K₀ + k < K₀ then h else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        have e3 : ∑ k ∈ Finset.range K₀, h * Real.exp (-(a * h) * ((k - K₀ : ℕ) : ℝ)) = h * K₀ := by
          rw [Finset.sum_congr rfl fun k hk => by
            rw [show k - K₀ = 0 by have := Finset.mem_range.1 hk; omega]]
          simp [mul_comm]
        have e4 : ∑ k ∈ Finset.range N, h * Real.exp (-(a * h) * ((K₀ + k - K₀ : ℕ) : ℝ))
            = ∑ j ∈ Finset.range N, h * Real.exp (-(a * h) * j) := by
          refine Finset.sum_congr rfl fun k _ => by rw [show K₀ + k - K₀ = k by omega]
        rw [e1, e2, e3, e4]; ring
    _ ≤ (4 + 2 * Real.log (1 / h)) / a := by
        have hg := geom_sum_exp_le (a * h) hah0 N
        have h3 : h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) ≤ (1 + a * h) / a := by
          calc h * ∑ j ∈ Finset.range N, Real.exp (-(a * h) * j) ≤ h * ((1 + a * h) / (a * h)) :=
                mul_le_mul_of_nonneg_left hg hh.le
            _ = (1 + a * h) / a := by field_simp
        have h4 : (K₀ : ℝ) * h ≤ Real.log (1 / h) / a + h := by
          have : (K₀ : ℝ) * h < (Real.log (1 / h) / (a * h) + 1) * h :=
            mul_lt_mul_of_pos_right hK1 hh
          have e : (Real.log (1 / h) / (a * h) + 1) * h = Real.log (1 / h) / a + h := by
            field_simp
          linarith
        have h5 : h ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
        have e6 : (4 + 2 * Real.log (1 / h)) / a = 2 * (Real.log (1 / h) / a) + 4 * (1 / a) := by
          field_simp; ring
        have e7 : (1 + a * h) / a = 1 / a + h := by field_simp
        rw [e6]; rw [e7] at h3
        nlinarith

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem lapNormSq_nonneg {d : ℕ} (b : SDEState d → SDEState d) : 0 ≤ lapNormSq b :=
  Real.iSup_nonneg fun _ => sq_nonneg _

/-- Standing hypotheses for a level with coarse step `h`. -/
structure LHyp {d : ℕ} (b : SDEState d → SDEState d) (L α h : ℝ) : Prop where
  lip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖
  conv : MLLangevin.ConvexA1.CondC b α
  hα : 0 < α
  hαL : α ≤ L
  hα1 : α ≤ 1
  c2 : C2Bounded b
  hh : 0 < h
  hhα : h ≤ α / (2 * L ^ 2)
  hh1 : h ≤ 1 / 2

section level
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

theorem LHyp.L2pos (H : LHyp b L α h) : 0 < L ^ 2 := by
  have := lt_of_lt_of_le H.hα H.hαL; positivity

theorem LHyp.hL2 (H : LHyp b L α h) : h * L ^ 2 ≤ α / 2 := by
  have := H.hhα; rw [le_div_iff₀ (by have := H.L2pos; positivity)] at this; linarith

theorem LHyp.half (H : LHyp b L α h) : LHyp b L α (h / 2) where
  lip := H.lip
  conv := H.conv
  hα := H.hα
  hαL := H.hαL
  hα1 := H.hα1
  c2 := H.c2
  hh := by linarith [H.hh]
  hhα := by linarith [H.hhα, H.hh]
  hh1 := by linarith [H.hh1]

theorem LHyp.hbm (H : LHyp b L α h) : Measurable b := (continuous_of_normLip b H.lip).measurable

def pairN {E : Type*} [Add E] (z : ℕ → E) : ℕ → E := fun k => z (2 * k) + z (2 * k + 1)

theorem measurable_pairN : Measurable (pairN : (ℕ → SDEState d) → ℕ → SDEState d) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)

theorem pairN_splice {E : Type*} [Add E] (m : ℕ) (z z' : ℕ → E) :
    pairN (splice (2 * m) z z') = splice m (pairN z) (pairN z') := by
  funext i
  simp only [pairN, splice]
  by_cases hi : i < m
  · simp [hi, show 2 * i < 2 * m by omega, show 2 * i + 1 < 2 * m by omega]
  · simp only [hi, if_false, show ¬ (2 * i < 2 * m) by omega, show ¬ (2 * i + 1 < 2 * m) by omega]
    congr 2 <;> omega

theorem gradNorm_nonneg' (b : SDEState d → SDEState d) : 0 ≤ gradNorm b :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem upsilon_ge (b : SDEState d → SDEState d) {σ α L : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hL : 0 < L)
    (x₀ : SDEState d) :
    1 ≤ Upsilon2Sq b σ α L x₀ ∧ ‖b x₀‖ ^ 2 / α ^ 2 + σ ^ 4 * lapNormSq b / L ^ 4 + σ ^ 2 * d / α
      ≤ Upsilon2Sq b σ α L x₀ := by
  unfold Upsilon2Sq
  refine ⟨le_max_left _ _, le_trans ?_ (le_max_right _ _)⟩
  have h1 : 0 ≤ σ * Real.sqrt α / L ^ 3 * gradNorm b * ‖b x₀‖ := by
    have := gradNorm_nonneg' b; positivity
  have h2 : 0 ≤ σ ^ 2 * α * Real.sqrt d / L ^ 3 * gradNorm b := by
    have := gradNorm_nonneg' b; positivity
  have e1 : (α ^ 2)⁻¹ * ‖b x₀‖ ^ 2 = ‖b x₀‖ ^ 2 / α ^ 2 := by ring
  have e2 : σ ^ 4 / L ^ 4 * lapNormSq b = σ ^ 4 * lapNormSq b / L ^ 4 := by ring
  linarith

/-- The Euler moment constant is controlled by `Υ`. -/
theorem M0_le_upsilon (b : SDEState d → SDEState d) {σ α L : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hαL : α ≤ L) (x₀ : SDEState d) :
    ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α ≤ 5 * Upsilon2Sq b σ α L x₀ := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  obtain ⟨h1, h2⟩ := upsilon_ge b hσ hα hL x₀
  have hl : 0 ≤ σ ^ 4 * lapNormSq b / L ^ 4 := by
    have := lapNormSq_nonneg b; positivity
  have hLα : 1 / L ^ 2 ≤ 1 / α ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have : ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) ≤ 3 * (‖b x₀‖ ^ 2 / α ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left hLα (sq_nonneg ‖b x₀‖)
    have e : ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        = ‖b x₀‖ ^ 2 * (1 / L ^ 2) + 2 * (‖b x₀‖ ^ 2 * (1 / α ^ 2)) := by ring
    have e' : ‖b x₀‖ ^ 2 / α ^ 2 = ‖b x₀‖ ^ 2 * (1 / α ^ 2) := by ring
    rw [e, e']; linarith
  have : 0 ≤ σ ^ 2 * d / α := by positivity
  have : 0 ≤ ‖b x₀‖ ^ 2 / α ^ 2 := by positivity
  have e2 : 2 * σ ^ 2 * d / α = 2 * (σ ^ 2 * d / α) := by ring
  rw [e2]; linarith

theorem confl_real (u α h σ B Y Λ D Υ : ℝ) (hα : 0 < α) (hu : 1 ≤ u) (hh : 0 < h)
    (hhL : h * (u * α) ^ 2 ≤ α / 2) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hU : B / α ^ 2 + σ ^ 4 * Λ / (u * α) ^ 4 + σ ^ 2 * D / α ≤ Υ) :
    2 * h ^ 2 / α * (((u * α) ^ 2 / (4 * α) + h * (u * α) ^ 2 / 16) * (2 * B
          + 2 * (u * α) ^ 2 * (Y + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * D / α)))
          + (σ ^ 4 * Λ / (16 * α) + (u * α) ^ 2 * σ ^ 2 * D / 8))
      ≤ h ^ 2 * (((u * α) ^ 2 / α) ^ 2 * (5 * Υ + 5 / 4 * Y)) := by
  have hu0 : 0 < u := by linarith
  have hc1 : (u * α) ^ 2 / (4 * α) + h * (u * α) ^ 2 / 16 ≤ 5 * (u * α) ^ 2 / (16 * α) := by
    have h1 : h * (u * α) ^ 2 ≤ α := by linarith
    have : α ≤ (u * α) ^ 2 / α := by
      rw [le_div_iff₀ hα]; nlinarith [mul_pos hα hα, mul_le_mul_of_nonneg_right hu (le_of_lt hα)]
    have e : 5 * (u * α) ^ 2 / (16 * α) = (u * α) ^ 2 / (4 * α) + ((u * α) ^ 2 / α) / 16 := by
      field_simp; ring
    rw [e]; linarith
  have hbr : 0 ≤ 2 * B + 2 * (u * α) ^ 2 * (Y + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2)
      + 2 * σ ^ 2 * D / α)) := by positivity
  have step1 := mul_le_mul_of_nonneg_right hc1 hbr
  have hpos : 0 ≤ 2 * h ^ 2 / α := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left step1 _) hpos) ?_
  have eL : 2 * h ^ 2 / α * (5 * (u * α) ^ 2 / (16 * α) * (2 * B + 2 * (u * α) ^ 2 * (Y
      + (B * (1 / (u * α) ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * D / α)))
      + (σ ^ 4 * Λ / (16 * α) + (u * α) ^ 2 * σ ^ 2 * D / 8))
      = h ^ 2 * (5 / 2 * u ^ 2 * B + 5 / 2 * u ^ 4 * B + 5 / 4 * u ^ 4 * α ^ 2 * Y
        + 5 / 2 * u ^ 4 * α * σ ^ 2 * D + σ ^ 4 * Λ / (8 * α ^ 2) + u ^ 2 * α * σ ^ 2 * D / 4) := by
    field_simp; ring
  have eU : 5 * (u ^ 4 * α ^ 2) * (B / α ^ 2 + σ ^ 4 * Λ / (u * α) ^ 4 + σ ^ 2 * D / α)
      = 5 * u ^ 4 * B + 5 * (σ ^ 4 * Λ / α ^ 2) + 5 * u ^ 4 * (α * σ ^ 2 * D) := by
    field_simp; try ring
  have eR : h ^ 2 * (((u * α) ^ 2 / α) ^ 2 * (5 * Υ + 5 / 4 * Y))
      = h ^ 2 * (5 * (u ^ 4 * α ^ 2) * Υ + 5 / 4 * u ^ 4 * α ^ 2 * Y) := by
    field_simp; try ring
  rw [eL, eR]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  have h1 := mul_le_mul_of_nonneg_left hU (by positivity : (0:ℝ) ≤ 5 * (u ^ 4 * α ^ 2))
  rw [eU] at h1
  have hu2 : u ^ 2 ≤ u ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hu]
  have hsd : 0 ≤ α * σ ^ 2 * D := by positivity
  have hl : 0 ≤ σ ^ 4 * Λ / α ^ 2 := by positivity
  have e3 : σ ^ 4 * Λ / (8 * α ^ 2) = (1 / 8) * (σ ^ 4 * Λ / α ^ 2) := by ring
  have e5 : 5 / 2 * u ^ 4 * α * σ ^ 2 * D = 5 / 2 * (u ^ 4 * (α * σ ^ 2 * D)) := by ring
  have e6 : u ^ 2 * α * σ ^ 2 * D / 4 = 1 / 4 * (u ^ 2 * (α * σ ^ 2 * D)) := by ring
  have e7 : 5 / 2 * u ^ 2 * B = 5 / 2 * (u ^ 2 * B) := by ring
  have e8 : 5 / 2 * u ^ 4 * B = 5 / 2 * (u ^ 4 * B) := by ring
  have e9 : 5 * u ^ 4 * B = 5 * (u ^ 4 * B) := by ring
  rw [e3, e5, e6, e7, e8]; rw [e9] at h1
  have p1 := mul_le_mul_of_nonneg_right hu2 hB
  have p2 := mul_le_mul_of_nonneg_right hu2 hsd
  have p3 : 0 ≤ u ^ 4 * (α * σ ^ 2 * D) := by positivity
  have p4 : 0 ≤ u ^ 4 * B := by positivity
  linarith

/-- The confluence constant from a start `y`, relative to `Υ` and `λ = L²/α`. -/
theorem confl_const_le (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) :
    2 * h ^ 2 / α * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b x₀‖ ^ 2
          + 2 * L ^ 2 * (‖y - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))
      ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)) := by
  have hα := H.hα
  have hL : 0 < L := lt_of_lt_of_le hα H.hαL
  obtain ⟨-, hU⟩ := upsilon_ge b hσ hα hL x₀
  have hu : 1 ≤ L / α := by rw [le_div_iff₀ hα]; linarith [H.hαL]
  have hLu : L / α * α = L := by field_simp
  have := confl_real (L / α) α h σ (‖b x₀‖ ^ 2) (‖y - x₀‖ ^ 2) (lapNormSq b) (d : ℝ)
    (Upsilon2Sq b σ α L x₀) hα hu H.hh (by rw [hLu]; exact H.hL2) (sq_nonneg _) (sq_nonneg _)
    (lapNormSq_nonneg b) (Nat.cast_nonneg d) (by rw [hLu]; exact hU)
  rw [hLu] at this
  exact this

theorem lip_abs_le {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x y : SDEState d) :
    |f x - f y| ≤ K * ‖x - y‖ := by
  have := hf.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this

theorem LHyp.hhα' (H : LHyp b L α h) : h ≤ α / L ^ 2 := by
  have h2 := H.L2pos
  calc h ≤ α / (2 * L ^ 2) := H.hhα
    _ ≤ α / L ^ 2 := div_le_div_of_nonneg_left H.hα.le h2 (by linarith)

theorem LHyp.hlam (H : LHyp b L α h) : h * (L ^ 2 / α) ≤ 1 / 2 := by
  have := H.hL2; rw [mul_div_assoc', div_le_iff₀ H.hα]; linarith

/-- Fine chain (step `h/2`) second moment. -/
theorem fine_moment (H : LHyp b L α h) (x x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ (h / 2) x z n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ (h / 2) x z n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) :=
  eulerSeq_sq_moment H.lip H.conv H.hα H.hαL H.half.hh H.half.hhα x x₀ n

theorem measurable_coarse (H : LHyp b L α h) (y : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h y (pairN z) n) :=
  (measurable_eulerSeq_z b σ h H.hbm y n).comp measurable_pairN

theorem measurable_fine (H : LHyp b L α h) (y : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ (h / 2) y z n) :=
  measurable_eulerSeq_z b σ (h / 2) H.hbm y n

/-- Confluence (coarse vs fine from the same start) in integral form. -/
theorem confl_int (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2)
      (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)) := by
  have hc := confluence_canonical (σ := σ) H.lip H.conv H.hα H.hαL H.c2 H.hh H.hhα' y x₀ n
  have hb := confl_const_le (σ := σ) H hσ x₀ y
  have hU := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  refine integrable_and_le_of_lintegral
    (((measurable_coarse H y n).sub (measurable_fine H y (2 * n))).norm.pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (by positivity) (hc.trans (ENNReal.ofReal_le_ofReal hb))

/-- Coarse chain second moment, via the triangle inequality through the fine chain. -/
theorem coarse_moment (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2)))
        + 2 * (‖y - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
  obtain ⟨i1, b1⟩ := confl_int (σ := σ) H hσ x₀ y n
  obtain ⟨i2, b2⟩ := fine_moment (σ := σ) H y x₀ (2 * n)
  have hle : ∀ z, ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2
      ≤ 2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2 := fun z => by
    have := norm_add_le (eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n))
      (eulerSeq b σ (h / 2) y z (2 * n) - x₀)
    rw [sub_add_sub_cancel] at this
    nlinarith [norm_nonneg (eulerSeq b σ h y (pairN z) n - x₀),
      sq_nonneg (‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖
        - ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖)]
  have iS : Integrable (fun z => 2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    (i1.const_mul 2).add (i2.const_mul 2)
  have iY : Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    iS.mono' (((measurable_coarse H y n).sub_const x₀).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨iY, ?_⟩
  calc _ ≤ ∫ z, (2 * ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2
        + 2 * ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2) ∂noiseLaw d (h / 2) :=
        integral_mono iY iS hle
    _ = 2 * ∫ z, ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) y z (2 * n)‖ ^ 2 ∂noiseLaw d (h / 2)
        + 2 * ∫ z, ‖eulerSeq b σ (h / 2) y z (2 * n) - x₀‖ ^ 2 ∂noiseLaw d (h / 2) := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

theorem sqrt_le_exp_half (x : ℝ) : Real.sqrt (1 + x) ≤ Real.exp (x / 2) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.sqrt (1 + x) ≤ Real.sqrt (Real.exp x) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (Real.exp (x / 2) ^ 2) := by rw [sq, ← Real.exp_add]; ring_nf
    _ = Real.exp (x / 2) := Real.sqrt_sq (Real.exp_pos _).le

theorem coarse_contract (H : LHyp b L α h) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - y‖ := by
  refine (eulerSeq_dist_le H.lip H.conv H.hα H.hαL H.hh H.hhα x y z k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := sqrt_le_exp_half (-2 * α * h + h ^ 2 * L ^ 2)
  rw [show 1 + (-2 * α * h + h ^ 2 * L ^ 2) = 1 - 2 * α * h + h ^ 2 * L ^ 2 by ring] at h1
  calc Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
      ≤ Real.exp ((-2 * α * h + h ^ 2 * L ^ 2) / 2) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem fine_contract (H : LHyp b L α h) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ (h / 2) x z (2 * k) - eulerSeq b σ (h / 2) y z (2 * k)‖
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - y‖ := by
  have Hh := H.half
  refine (eulerSeq_dist_le Hh.lip Hh.conv Hh.hα Hh.hαL Hh.hh Hh.hhα x y z (2 * k)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hc0 : 0 ≤ 1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    nlinarith [sq_nonneg (h / 2 * L)]
  rw [pow_mul, Real.sq_sqrt hc0]
  have h1 : 1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2 ≤ Real.exp (-((α - h * L ^ 2 / 2) * h)) := by
    have := Real.add_one_le_exp (-((α - h * L ^ 2 / 2) * h))
    have : 0 ≤ h ^ 2 * L ^ 2 := by positivity
    nlinarith
  calc (1 - 2 * α * (h / 2) + (h / 2) ^ 2 * L ^ 2) ^ k
      ≤ Real.exp (-((α - h * L ^ 2 / 2) * h)) ^ k := pow_le_pow_left₀ hc0 h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Square integrability of a Lipschitz functional of a random point with finite second moment. -/
theorem lip_comp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {g : Ω → SDEState d}
    (hg : Measurable g) (x₀ : SDEState d) (hg2 : Integrable (fun ω => ‖g ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω => f (g ω) ^ 2) μ ∧ Integrable (fun ω => f (g ω)) μ := by
  have hm : AEStronglyMeasurable (fun ω => f (g ω)) μ :=
    (hf.continuous.measurable.comp hg).aestronglyMeasurable
  have i2 : Integrable (fun ω => f (g ω) ^ 2) μ := by
    refine ((integrable_const (2 * f x₀ ^ 2)).add (hg2.const_mul (2 * (K : ℝ) ^ 2))).mono'
      (hm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := lip_abs_le hf (g ω) x₀
    have h2 : |f (g ω)| ≤ |f x₀| + K * ‖g ω - x₀‖ := by
      have := abs_sub_abs_le_abs_sub (f (g ω)) (f x₀); linarith
    have h3 : 0 ≤ (K : ℝ) * ‖g ω - x₀‖ := by positivity
    simp only [Pi.add_apply]
    nlinarith [sq_abs (f (g ω)), sq_abs (f x₀), abs_nonneg (f (g ω)), abs_nonneg (f x₀),
      sq_nonneg (|f x₀| - K * ‖g ω - x₀‖)]
  exact ⟨i2, integrable_of_sq hm i2⟩

theorem abs_integral_sub_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) {C : ℝ}
    (hC : ∀ ω, |u ω - v ω| ≤ C) : |∫ ω, u ω ∂μ - ∫ ω, v ω ∂μ| ≤ C := by
  rw [← integral_sub hu hv]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => u ω - v ω) (C := C)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  simpa using this

theorem abs_integral_sub_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    |∫ ω, u ω ∂μ - ∫ ω, v ω ∂μ| ≤ ∫ ω, |u ω - v ω| ∂μ := by
  rw [← integral_sub hu hv]; exact abs_integral_le_integral_abs

/-- The expected difference of fine and coarse `f`-values `k` coarse steps ahead, from `(x, y)`. -/
noncomputable def phiK (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ) (k : ℕ)
    (p : SDEState d × SDEState d) : ℝ :=
  ∫ z, (f (eulerSeq b σ (h / 2) p.1 z (2 * k)) - f (eulerSeq b σ h p.2 (pairN z) k))
    ∂noiseLaw d (h / 2)

section phi
variable {f : SDEState d → ℝ} {K : ℝ≥0}

theorem int_fine (H : LHyp b L α h) (hf : LipschitzWith K f) (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ (h / 2) x z n)) (noiseLaw d (h / 2)) :=
  (lip_comp_sq hf (measurable_fine H x n) x (fine_moment H x x n).1).2

theorem int_coarse (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (y : SDEState d)
    (n : ℕ) : Integrable (fun z => f (eulerSeq b σ h y (pairN z) n)) (noiseLaw d (h / 2)) :=
  (lip_comp_sq hf (measurable_coarse H y n) y (coarse_moment H hσ y y n).1).2

theorem phiK_eq (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (k : ℕ)
    (p : SDEState d × SDEState d) :
    phiK b σ h f k p = ∫ z, f (eulerSeq b σ (h / 2) p.1 z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h p.2 (pairN z) k) ∂noiseLaw d (h / 2) :=
  integral_sub (int_fine H hf p.1 _) (int_coarse H hσ hf p.2 k)

theorem LHyp.rate_nonneg (H : LHyp b L α h) : 0 ≤ (α - h * L ^ 2 / 2) * h := by
  have := H.hL2; have := H.hh; have := H.hα
  exact mul_nonneg (by linarith) H.hh.le

theorem exp_rate_le_one (H : LHyp b L α h) (k : ℕ) :
    Real.exp (-((α - h * L ^ 2 / 2) * h) * k) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := H.rate_nonneg
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Bound A: `|φ_k(x, y)| ≤ K|x − y| + K·√(confluence constant from y)`. -/
theorem phiK_boundA (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (k : ℕ) (x y : SDEState d) :
    |phiK b σ h f k (x, y)| ≤ K * ‖x - y‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀ + 5 / 4 * ‖y - x₀‖ ^ 2))) := by
  rw [phiK_eq H hσ hf]
  simp only
  have e : ∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)
      = (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ (h / 2) y z (2 * k)) ∂noiseLaw d (h / 2))
      + (∫ z, f (eulerSeq b σ (h / 2) y z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_sub_le_const (int_fine H hf x _) (int_fine H hf y _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    have := fine_contract (σ := σ) H x y z k
    have h1 := exp_rate_le_one H k
    have : ‖eulerSeq b σ (h / 2) x z (2 * k) - eulerSeq b σ (h / 2) y z (2 * k)‖ ≤ ‖x - y‖ := by
      nlinarith [norm_nonneg (x - y)]
    exact mul_le_mul_of_nonneg_left this K.2
  · refine (abs_integral_sub_le_integral (int_fine H hf y _) (int_coarse H hσ hf y k)).trans ?_
    obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ y k
    have hmeas : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h y (pairN z) k
        - eulerSeq b σ (h / 2) y z (2 * k)‖) (noiseLaw d (h / 2)) :=
      ((measurable_coarse H y k).sub (measurable_fine H y (2 * k))).norm.aestronglyMeasurable
    have hn := integral_norm_le_sqrt hmeas (by simpa using ic)
    have hpt : ∀ z, |f (eulerSeq b σ (h / 2) y z (2 * k)) - f (eulerSeq b σ h y (pairN z) k)|
        ≤ K * ‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖ := fun z => by
      rw [norm_sub_rev]; exact lip_abs_le hf _ _
    have iK : Integrable (fun z => (K : ℝ) * ‖eulerSeq b σ h y (pairN z) k
        - eulerSeq b σ (h / 2) y z (2 * k)‖) (noiseLaw d (h / 2)) := by
      refine Integrable.const_mul ?_ _
      exact integrable_of_sq hmeas (by simpa using ic)
    calc _ ≤ ∫ z, (K : ℝ) * ‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖
          ∂noiseLaw d (h / 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) iK
            (Filter.Eventually.of_forall hpt)
      _ = K * ∫ z, |‖eulerSeq b σ h y (pairN z) k - eulerSeq b σ (h / 2) y z (2 * k)‖|
          ∂noiseLaw d (h / 2) := by rw [integral_const_mul]; simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (hn.trans (Real.sqrt_le_sqrt ?_)) K.2
          simpa using bc

/-- Bound B: `|φ_k(x, y) − φ_k(x₀, x₀)| ≤ K e^{−a h k}(|x − x₀| + |y − x₀|)`. -/
theorem phiK_boundB (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (k : ℕ) (x y : SDEState d) :
    |phiK b σ h f k (x, y) - phiK b σ h f k (x₀, x₀)|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * (‖x - x₀‖ + ‖y - x₀‖) := by
  rw [phiK_eq H hσ hf, phiK_eq H hσ hf]
  simp only
  have e : (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2))
      - (∫ z, f (eulerSeq b σ (h / 2) x₀ z (2 * k)) ∂noiseLaw d (h / 2)
      - ∫ z, f (eulerSeq b σ h x₀ (pairN z) k) ∂noiseLaw d (h / 2))
      = (∫ z, f (eulerSeq b σ (h / 2) x z (2 * k)) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ (h / 2) x₀ z (2 * k)) ∂noiseLaw d (h / 2))
      - (∫ z, f (eulerSeq b σ h y (pairN z) k) ∂noiseLaw d (h / 2)
        - ∫ z, f (eulerSeq b σ h x₀ (pairN z) k) ∂noiseLaw d (h / 2)) := by ring
  rw [e, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_sub_le_const (int_fine H hf x _) (int_fine H hf x₀ _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fine_contract (σ := σ) H x x₀ z k) K.2
  · refine abs_integral_sub_le_const (int_coarse H hσ hf y _) (int_coarse H hσ hf x₀ _) fun z => ?_
    refine (lip_abs_le hf _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_contract (σ := σ) H y x₀ (pairN z) k) K.2

end phi

theorem add_sq_le_two (a c : ℝ) : (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by
  nlinarith [sq_nonneg (a - c)]

theorem integral_lin3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (c1 c2 c3 : ℝ) :
    ∫ ω, (c1 * A ω + c2 + c3 * B ω) ∂μ = c1 * ∫ ω, A ω ∂μ + c2 + c3 * ∫ ω, B ω ∂μ := by
  rw [integral_add (f := fun ω => c1 * A ω + c2) (g := fun ω => c3 * B ω)
    ((hA.const_mul c1).add (integrable_const c2)) (hB.const_mul c3),
    integral_add (f := fun ω => c1 * A ω) (g := fun _ => c2) (hA.const_mul c1) (integrable_const c2),
    integral_const_mul, integral_const_mul, integral_const]
  simp

theorem sqrt_mul_sqrt_le {A B A0 B0 C : ℝ} (hA : A ≤ A0) (hB : B ≤ B0) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0)
    (hC : 0 ≤ C) (h : A0 * B0 ≤ C ^ 2) : Real.sqrt A * Real.sqrt B ≤ C := by
  calc Real.sqrt A * Real.sqrt B ≤ Real.sqrt A0 * Real.sqrt B0 :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (A0 * B0) := (Real.sqrt_mul hA0 _).symm
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h
    _ = C := Real.sqrt_sq hC

/-- The level difference `D_m = f(X^{h/2}_{2m}) − f(X^h_m)` on the canonical space. -/
noncomputable def levD (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (m : ℕ) (z : ℕ → SDEState d) : ℝ :=
  f (eulerSeq b σ (h / 2) x₀ z (2 * m)) - f (eulerSeq b σ h x₀ (pairN z) m)

section cov
variable {f : SDEState d → ℝ} {K : ℝ≥0}

theorem LHyp.hlam_sq (H : LHyp b L α h) : h ^ 2 * (L ^ 2 / α) ^ 2 ≤ 1 / 4 := by
  have h1 := H.hlam
  have h0 : 0 ≤ h * (L ^ 2 / α) := by have := H.hh; have := H.hα; positivity
  have : h ^ 2 * (L ^ 2 / α) ^ 2 = (h * (L ^ 2 / α)) ^ 2 := by ring
  rw [this]; nlinarith

/-- Coarse moment from `x₀`: `E|X^h_n − x₀|² ≤ 12.5 Υ`. -/
theorem coarse_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 25 / 2 * Upsilon2Sq b σ α L x₀ := by
  obtain ⟨i, hb⟩ := coarse_moment (σ := σ) H hσ x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]
  have hM := M0_le_upsilon b hσ H.hα H.hαL x₀
  have hU := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  have hl := H.hlam_sq
  have e : h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀))
      = (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hl (by linarith : (0:ℝ) ≤ 5 * Upsilon2Sq b σ α L x₀)
  linarith

theorem fine_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 5 * Upsilon2Sq b σ α L x₀ := by
  obtain ⟨i, hb⟩ := fine_moment (σ := σ) H x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact M0_le_upsilon b hσ H.hα H.hαL x₀

theorem levD_props (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m : ℕ) :
    Measurable (levD b σ h f x₀ m) ∧
    Integrable (fun z => levD b σ h f x₀ m z ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, levD b σ h f x₀ m z ^ 2 ∂noiseLaw d (h / 2)
      ≤ (K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * (5 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at bc
  have hm : Measurable (levD b σ h f x₀ m) :=
    (hf.continuous.measurable.comp (measurable_fine H x₀ (2 * m))).sub
      (hf.continuous.measurable.comp (measurable_coarse H x₀ m))
  have hpt : ∀ z, levD b σ h f x₀ m z ^ 2
      ≤ (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2 :=
    fun z => by
      have := lip_abs_le hf (eulerSeq b σ (h / 2) x₀ z (2 * m)) (eulerSeq b σ h x₀ (pairN z) m)
      rw [norm_sub_rev] at this
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have i2 : Integrable (fun z => levD b σ h f x₀ m z ^ 2) (noiseLaw d (h / 2)) :=
    (ic.const_mul ((K : ℝ) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨hm, i2, ?_⟩
  calc _ ≤ ∫ z, (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        ∂noiseLaw d (h / 2) := integral_mono i2 (ic.const_mul _) hpt
    _ = (K : ℝ) ^ 2 * ∫ z, ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        ∂noiseLaw d (h / 2) := integral_const_mul _ _
    _ ≤ (K : ℝ) ^ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀))) :=
        mul_le_mul_of_nonneg_left bc (by positivity)
    _ = _ := by ring

theorem boundA_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) :
    Integrable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Upsilon2Sq b σ α L x₀
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 53 * ((K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at bc
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set Q := (K : ℝ) ^ 2 * (h ^ 2 * (L ^ 2 / α) ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2
      ≤ 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        + 10 * Q * Υ + 5 / 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2 := fun z => by
    refine (add_sq_le_two _ _).trans (le_of_eq ?_)
    have hq : 0 ≤ h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)) := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hq, norm_sub_rev (eulerSeq b σ (h / 2) x₀ z (2 * m))]
    rw [hQ]; ring
  have hmA : Measurable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)))) ^ 2) := by
    have m1 := measurable_fine (σ := σ) H x₀ (2 * m)
    have m2 := measurable_coarse (σ := σ) H x₀ m
    fun_prop
  have iU : Integrable (fun z => 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m
      - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2 + 10 * Q * Υ
        + 5 / 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    ((ic.const_mul _).add (integrable_const _)).add (iW.const_mul _)
  have iA := iU.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨iA, (integral_mono iA iU hpt).trans ?_⟩
  rw [integral_lin3 ic iW]
  have h1 := mul_le_mul_of_nonneg_left bc (by positivity : (0:ℝ) ≤ 2 * (K : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left bW (by positivity : (0:ℝ) ≤ 5 / 2 * Q)
  have e1 : 2 * (K : ℝ) ^ 2 * (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ))) = 10 * (Q * Υ) := by
    rw [hQ]; ring
  have e2 : 5 / 2 * Q * (25 / 2 * Υ) = 125 / 4 * (Q * Υ) := by ring
  have e3 : 10 * Q * Υ = 10 * (Q * Υ) := by ring
  have e4 : 53 * (Q * Υ) = 53 * (Q * Υ) := rfl
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  linarith

theorem boundB_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) (e : ℝ) :
    Integrable (fun z => ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 36 * ((K : ℝ) ^ 2 * e ^ 2 * Upsilon2Sq b σ α L x₀) := by
  obtain ⟨iX, bX⟩ := fine_moment0 (σ := σ) H hσ x₀ (2 * m)
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set Q := (K : ℝ) ^ 2 * e ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ z, ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2
      ≤ 2 * Q * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖ ^ 2 + 0
        + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2 := fun z => by
    rw [mul_add]
    refine (add_sq_le_two _ _).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hmA : Measurable (fun z => ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2) := by
    have m1 := measurable_fine (σ := σ) H x₀ (2 * m)
    have m2 := measurable_coarse (σ := σ) H x₀ m
    fun_prop
  have iU : Integrable (fun z => 2 * Q * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖ ^ 2 + 0
        + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    ((iX.const_mul _).add (integrable_const _)).add (iW.const_mul _)
  have iA := iU.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨iA, (integral_mono iA iU hpt).trans ?_⟩
  rw [integral_lin3 iX iW]
  have h1 := mul_le_mul_of_nonneg_left bX (by positivity : (0:ℝ) ≤ 2 * Q)
  have h2 := mul_le_mul_of_nonneg_left bW (by positivity : (0:ℝ) ≤ 2 * Q)
  have e1 : 2 * Q * (5 * Υ) = 10 * (Q * Υ) := by ring
  have e2 : 2 * Q * (25 / 2 * Υ) = 25 * (Q * Υ) := by ring
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2
  have : 36 * ((K : ℝ) ^ 2 * e ^ 2 * Υ) = 36 * (Q * Υ) := by rw [hQ]
  rw [this]
  linarith

theorem measurable_phiK (H : LHyp b L α h) (hf : LipschitzWith K f) (k : ℕ) :
    Measurable (phiK b σ h f k) := by
  have hs : StronglyMeasurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
      f (eulerSeq b σ (h / 2) q.1.1 q.2 (2 * k)) - f (eulerSeq b σ h q.1.2 (pairN q.2) k)) := by
    apply Measurable.stronglyMeasurable
    have m1 : Measurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
        eulerSeq b σ (h / 2) q.1.1 q.2 (2 * k)) :=
      (measurable_eulerSeq b σ (h / 2) H.hbm (2 * k)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have m2 : Measurable (fun q : (SDEState d × SDEState d) × (ℕ → SDEState d) =>
        eulerSeq b σ h q.1.2 (pairN q.2) k) :=
      (measurable_eulerSeq b σ h H.hbm k).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_pairN.comp measurable_snd))
    exact (hf.continuous.measurable.comp m1).sub (hf.continuous.measurable.comp m2)
  exact (hs.integral_prod_right' (ν := noiseLaw d (h / 2))).measurable

/-- Covariance decay of the level differences (analogue of Lemma 3.2 of the source):
`|Cov(D_m, D_{m+k})| ≤ 17 K² (hλ) Υ max(λ, 1) min(h, e^{−a h k})`, `λ = L²/α`, `a = α − hL²/2`. -/
theorem cov_levD (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m k : ℕ) :
    |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
        - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2))
          * ∫ z, levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)|
      ≤ 17 * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1
        * min h (Real.exp (-((α - h * L ^ 2 / 2) * h) * k)) := by
  let Sm : (ℕ → SDEState d) → SDEState d × SDEState d := fun z =>
    (eulerSeq b σ (h / 2) x₀ z (2 * m), eulerSeq b σ h x₀ (pairN z) m)
  let Sn : (ℕ → SDEState d) → SDEState d × SDEState d := fun z =>
    (eulerSeq b σ (h / 2) x₀ z (2 * (m + k)), eulerSeq b σ h x₀ (pairN z) (m + k))
  let Ψ : SDEState d × SDEState d → (ℕ → SDEState d) → SDEState d × SDEState d := fun p z' =>
    (eulerSeq b σ (h / 2) p.1 z' (2 * k), eulerSeq b σ h p.2 (pairN z') k)
  let F : SDEState d × SDEState d → ℝ := fun p => f p.1 - f p.2
  have hSm : ∀ z z', Sm (splice (2 * m) z z') = Sm z := fun z z' => by
    simp only [Sm, pairN_splice]
    rw [eulerSeq_splice_le b σ (h / 2) x₀ (2 * m) z z' (2 * m) le_rfl,
      eulerSeq_splice_le b σ h x₀ m (pairN z) (pairN z') m le_rfl]
  have hSn : ∀ z z', Sn (splice (2 * m) z z') = Ψ (Sm z) z' := fun z z' => by
    simp only [Sn, Ψ, Sm, pairN_splice]
    rw [show 2 * (m + k) = 2 * m + 2 * k by ring, eulerSeq_splice_add, eulerSeq_splice_add]
  obtain ⟨hDm, iDm2, bDm⟩ := levD_props (σ := σ) H hσ hf x₀ m
  obtain ⟨hDn, iDn2, -⟩ := levD_props (σ := σ) H hσ hf x₀ (m + k)
  have hFG : Integrable (fun z => F (Sm z) * F (Sn z)) (noiseLaw d (h / 2)) :=
    integrable_mul_of_sq hDm.aestronglyMeasurable hDn.aestronglyMeasurable iDm2 iDn2
  have hG : Integrable (fun z => F (Sn z)) (noiseLaw d (h / 2)) :=
    integrable_of_sq hDn.aestronglyMeasurable iDn2
  obtain ⟨e1, e2⟩ := integral_markov (gaussInc d (h / 2)) (2 * m) Sm Sn Ψ hSm hSn F F hFG hG
  have e1' : ∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
      = ∫ z, levD b σ h f x₀ m z * phiK b σ h f k (Sm z) ∂noiseLaw d (h / 2) := e1
  have e2' : ∫ z, levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
      = ∫ z, phiK b σ h f k (Sm z) ∂noiseLaw d (h / 2) := e2
  rw [e1', e2']
  -- common facts
  set Υ := Upsilon2Sq b σ α L x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  set ek := Real.exp (-((α - h * L ^ 2 / 2) * h) * k) with hek
  have hek0 : 0 ≤ ek := (Real.exp_pos _).le
  have hφm : Measurable (fun z => phiK b σ h f k (Sm z)) :=
    (measurable_phiK (σ := σ) H hf k).comp
      ((measurable_fine H x₀ (2 * m)).prodMk (measurable_coarse H x₀ m))
  obtain ⟨iA, bA⟩ := boundA_sq (K := K) (σ := σ) H hσ x₀ m
  obtain ⟨iB, bB⟩ := boundB_sq (K := K) (σ := σ) H hσ x₀ m ek
  have hgA : ∀ z, |phiK b σ h f k (Sm z) - 0| ≤ (K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m)
      - eulerSeq b σ h x₀ (pairN z) m‖ + K * Real.sqrt (h ^ 2 * ((L ^ 2 / α) ^ 2 * (5 * Υ
        + 5 / 4 * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) := fun z => by
    rw [sub_zero]; exact phiK_boundA (σ := σ) H hσ hf x₀ k _ _
  have hgB : ∀ z, |phiK b σ h f k (Sm z) - phiK b σ h f k (x₀, x₀)|
      ≤ (K : ℝ) * ek * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖) := fun z =>
    phiK_boundB (σ := σ) H hσ hf x₀ k _ _
  have hφ2 : Integrable (fun z => phiK b σ h f k (Sm z) ^ 2) (noiseLaw d (h / 2)) := by
    refine iA.mono' (hφm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hgA z; rw [sub_zero] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have cA := abs_cov_le 0 hDm.aestronglyMeasurable hφm.aestronglyMeasurable iDm2 hφ2 iA hgA
  have cB := abs_cov_le _ hDm.aestronglyMeasurable hφm.aestronglyMeasurable iDm2 hφ2 iB hgB
  set lam := L ^ 2 / α with hlam
  have hlam0 : 0 ≤ lam := by have := H.hα; positivity
  have hh0 : 0 ≤ h := H.hh.le
  set Q := (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hKU : 0 ≤ (K : ℝ) ^ 2 * Υ := by positivity
  -- bound A in closed form
  have cA' := cA.trans (sqrt_mul_sqrt_le bDm bA (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h)) (by
      have e : (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * (5 * Υ) * (53 * ((K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * Υ))
          = 265 * ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg ((K : ℝ) ^ 2 * (h * lam) * Υ * lam * h)]))
  have cB' := cB.trans (sqrt_mul_sqrt_le bDm bB (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek)) (by
      have e : (K : ℝ) ^ 2 * (h ^ 2 * lam ^ 2) * (5 * Υ) * (36 * ((K : ℝ) ^ 2 * ek ^ 2 * Υ))
          = 180 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg ((K : ℝ) ^ 2 * (h * lam) * Υ * ek)]))
  have hP : 0 ≤ (K : ℝ) ^ 2 * (h * lam) * Υ := by positivity
  have hmx1 : 1 ≤ max lam 1 := le_max_right _ _
  have hmxl : lam ≤ max lam 1 := le_max_left _ _
  rcases le_total h ek with hle | hle
  · rw [min_eq_left hle]
    refine cA'.trans (le_of_le_of_eq ?_ (by ring : 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * h)
      = 17 * (K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * h))
    have := mul_le_mul_of_nonneg_left hmxl (mul_nonneg hP hh0)
    nlinarith
  · rw [min_eq_right hle]
    refine cB'.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hmx1 (mul_nonneg hP hek0)
    have h2 : 0 ≤ (K : ℝ) ^ 2 * (h * lam) * Υ * ek := mul_nonneg hP hek0
    have e1 : 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek) = 14 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek * 1) := by
      ring
    have e2 : 17 * (K : ℝ) ^ 2 * (h * lam) * Υ * max lam 1 * ek
        = 17 * ((K : ℝ) ^ 2 * (h * lam) * Υ * ek * max lam 1) := by ring
    rw [e1, e2]
    linarith

/-- Variance of a weighted pathwise sum of level differences (analogue of Lemma 3.2 / Prop. 3.1
of the source with `𝔞 = 2`): for weights `0 ≤ w_n ≤ η`,
`Var(Σ_{n<N} w_n D_n) ≤ 46 η (Σ w) K² (hλ) Υ max(λ,1) (4 + 2 log(1/h)) / α`. -/
theorem var_level (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n z
        - ∫ y, ∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n y ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
  set C := 17 * (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1
    with hC
  set a := α - h * L ^ 2 / 2 with ha
  have hU : 1 ≤ Upsilon2Sq b σ α L x₀ :=
    (upsilon_ge b hσ H.hα (lt_of_lt_of_le H.hα H.hαL) x₀).1
  have hC0 : 0 ≤ C := by
    have := H.hα; have := H.hh
    have : 0 ≤ max (L ^ 2 / α) 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hcov : ∀ m n, m ≤ n → |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ n z ∂noiseLaw d (h / 2)
      - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2)) * ∫ z, levD b σ h f x₀ n z ∂noiseLaw d (h / 2)|
      ≤ C * min h (Real.exp (-(a * h) * ((n - m : ℕ) : ℝ))) := fun m n hmn => by
    have := cov_levD (σ := σ) H hσ hf x₀ m (n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact this
  have hv := var_wsum_le N (levD b σ h f x₀) (fun n => (levD_props (σ := σ) H hσ hf x₀ n).1.aestronglyMeasurable)
    (fun n => (levD_props (σ := σ) H hσ hf x₀ n).2.1) w η hw0 hwη
    (fun k => C * min h (Real.exp (-(a * h) * (k : ℝ))))
    (fun k => mul_nonneg hC0 (le_min H.hh.le (Real.exp_pos _).le)) hcov
  refine hv.trans ?_
  have ha0 : 3 * α / 4 ≤ a := by have := H.hL2; rw [ha]; linarith
  have hapos : 0 < a := by have := H.hα; linarith
  have hah : a * h ≤ 1 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    have : a * h ≤ α * h := mul_le_mul_of_nonneg_right (by rw [ha]; have := H.hL2; nlinarith [H.L2pos, H.hh]) H.hh.le
    linarith
  have hs := sum_min_exp_le h a H.hh (by linarith [H.hh1]) hapos hah N
  rw [← Finset.mul_sum]
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ H.hh]; linarith [H.hh1])
  have hη : 0 ≤ η := (hw0 0).trans (hwη 0)
  have hW : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw0 n
  have h1 : (4 + 2 * Real.log (1 / h)) / a ≤ (4 + 2 * Real.log (1 / h)) * (4 / (3 * α)) := by
    rw [div_le_iff₀ hapos]
    have : 0 ≤ 4 + 2 * Real.log (1 / h) := by linarith
    have e : (4 + 2 * Real.log (1 / h)) * (4 / (3 * α)) * a
        = (4 + 2 * Real.log (1 / h)) * (4 * a / (3 * α)) := by ring
    rw [e]
    have : 1 ≤ 4 * a / (3 * α) := by rw [le_div_iff₀ (by linarith [H.hα])]; linarith
    nlinarith
  have hP : 0 ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C := by positivity
  calc 2 * η * (∑ n ∈ Finset.range N, w n) * (C * ∑ i ∈ Finset.range N, min h (Real.exp (-(a * h) * (i : ℝ))))
      = 2 * η * (∑ n ∈ Finset.range N, w n) * C * ∑ i ∈ Finset.range N, min h (Real.exp (-(a * h) * (i : ℝ))) := by ring
    _ ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C * ((4 + 2 * Real.log (1 / h)) * (4 / (3 * α))) :=
        mul_le_mul_of_nonneg_left (hs.trans h1) hP
    _ = 136 / 3 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
        rw [hC]; field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
          have := H.hα; have := H.hh
          have : 0 ≤ max (L ^ 2 / α) 1 := le_trans zero_le_one (le_max_right _ _)
          have : 0 ≤ 4 + 2 * Real.log (1 / h) := by linarith
          positivity
        have e1 : 136 / 3 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α
            = 136 / 3 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α) := by ring
        have e2 : 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α
            = 46 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
            * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α) := by ring
        rw [e1, e2]; linarith

end cov

end level

end



end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

/-- Variance of the weighted level-difference sum. -/
theorem solution {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hb2 : C2Bounded b) (hσ : 0 < σ)
    (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (hh1 : h ≤ 1 / 2)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ (h / 2) x₀ z (2 * n))
          - f (eulerSeq b σ h x₀ (fun k => z (2 * k) + z (2 * k + 1)) n))
        - ∫ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ (h / 2) x₀ y (2 * n))
          - f (eulerSeq b σ h x₀ (fun k => y (2 * k) + y (2 * k + 1)) n)) ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by
  have H : LHyp b L α h := ⟨hLip, hC, hα, hαL, hα1, hb2, hh, hhα, hh1⟩
  exact var_level (σ := σ) H hσ hf x₀ N w η hw0 hwη

