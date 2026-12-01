-- Prove2me | solution 1 for MLLangevin.ConvexA1.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:02:08.643102+00:00
-- url     : https://prove2.me/submissions/e09b7ebf-1aea-4480-bf4d-8bd421208065

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting
import Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid
import Theorems.hex_45.hex_95.Thm_MLLangevin_ConvexA1_euler_bias_pi_a1
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

namespace MLLangevin.ConvexA1
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

/-- Coarse noise built from fine noise: `(pairN z)_k = z_{2k} + z_{2k+1}`. -/
def pairN {E : Type*} [Add E] (z : ℕ → E) : ℕ → E := fun k => z (2 * k) + z (2 * k + 1)

theorem measurable_pairN {d : ℕ} : Measurable (pairN : (ℕ → SDEState d) → ℕ → SDEState d) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)

theorem pairN_splice {E : Type*} [Add E] (m : ℕ) (z z' : ℕ → E) :
    pairN (splice (2 * m) z z') = splice m (pairN z) (pairN z') := by
  funext k
  simp only [pairN, splice]
  by_cases hk : k < m
  · simp [hk, show 2 * k < 2 * m by omega, show 2 * k + 1 < 2 * m by omega]
  · simp only [hk, if_false, show ¬ 2 * k < 2 * m by omega, show ¬ 2 * k + 1 < 2 * m by omega]
    congr 2 <;> omega

theorem integrable_norm_affine_sq_gaussInc' {d : ℕ} (s : ℝ) (y : SDEState d) (c : ℝ) :
    Integrable (fun ξ : SDEState d => ‖y + c • ξ‖ ^ 2) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_const (2 * ‖y‖ ^ 2)).add
    ((integrable_norm_sq_gaussInc (d := d) s).const_mul (2 * c ^ 2))) (by fun_prop)
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, norm_pow, norm_norm]
  have := norm_add_le y (c • ξ)
  rw [norm_smul, Real.norm_eq_abs] at this
  have h0 : 0 ≤ ‖y + c • ξ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - |c| * ‖ξ‖), sq_abs c, abs_nonneg c, norm_nonneg ξ, norm_nonneg y]

section
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Pointwise one-step confluence error (𝔞 = 1): one coarse step of size `h` from `v` versus two
fine steps of size `h/2` from `u`, first fine increment `ζ`. -/
theorem confl1_pt (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1) (u v ζ : SDEState d) :
    ‖(v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2
      ≤ (1 - α * h / 2) * ‖v - u‖ ^ 2
        + 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
  set A := (v + h • b v) - (u + h • b u) with hA
  set D := b u - b (u + (h / 2) • b u + σ • ζ) with hD
  have he : (v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • ζ)
      = A + (h / 2) • D := by
    rw [hA, hD, smul_sub]
    have : h • b u = (h / 2) • b u + (h / 2) • b u := by rw [← add_smul]; ring_nf
    rw [this]; abel
  have hAb : ‖A‖ ^ 2 ≤ (1 - α * h) * ‖v - u‖ ^ 2 := by
    have := drift_step_contract b h hLip hC hh.le v u
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  have hDb : ‖D‖ ≤ L * ‖(h / 2) • b u + σ • ζ‖ := by
    have h1 := hLip u (u + (h / 2) • b u + σ • ζ)
    have : u - (u + (h / 2) • b u + σ • ζ) = -((h / 2) • b u + σ • ζ) := by abel
    rwa [this, norm_neg] at h1
  have hL0 : 0 ≤ L * ‖(h / 2) • b u + σ • ζ‖ := (norm_nonneg _).trans hDb
  have hD2 : ‖D‖ ^ 2 ≤ L ^ 2 * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hDb 2
    nlinarith
  rw [he]
  have hexp : ‖A + (h / 2) • D‖ ^ 2 = ‖A‖ ^ 2 + h * inner ℝ A D + h ^ 2 / 4 * ‖D‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [hexp]
  set a := ‖A‖
  set δ := ‖D‖
  have hin : h * inner ℝ A D ≤ h * (a * δ) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hh.le
  have hyoung : h * (a * δ) ≤ α * h / 2 * a ^ 2 + h / (2 * α) * δ ^ 2 := by
    have : 0 ≤ h * (α * a - δ) ^ 2 / (2 * α) := by positivity
    have e : h * (α * a - δ) ^ 2 / (2 * α) = α * h / 2 * a ^ 2 + h / (2 * α) * δ ^ 2 - h * (a * δ) := by
      field_simp; ring
    linarith
  have hδc : h ^ 2 / 4 * δ ^ 2 ≤ h / (4 * α) * δ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hfin : a ^ 2 + α * h / 2 * a ^ 2 ≤ (1 - α * h / 2) * ‖v - u‖ ^ 2 := by
    have h1 : (1 + α * h / 2) * a ^ 2 ≤ (1 + α * h / 2) * ((1 - α * h) * ‖v - u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hAb (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (α * h)) (sq_nonneg ‖v - u‖)]
  have hcoef : h / (2 * α) * δ ^ 2 + h / (4 * α) * δ ^ 2
      ≤ 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
    have e : h / (2 * α) * δ ^ 2 + h / (4 * α) * δ ^ 2 = 3 * h / (4 * α) * δ ^ 2 := by
      field_simp; ring
    rw [e]
    have : 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2
        = 3 * h / (4 * α) * (L ^ 2 * ‖(h / 2) • b u + σ • ζ‖ ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  linarith

/-- The one-step confluence integrand averaged over the first fine increment. -/
theorem confl1_one_step (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1) (u v : SDEState d) :
    ∫⁻ ζ, ENNReal.ofReal (‖(v + h • b v) - (u + (h / 2) • b u)
        - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2) ∂gaussInc d (h / 2)
      ≤ ENNReal.ofReal ((1 - α * h / 2) * ‖v - u‖ ^ 2
          + h ^ 2 * (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b u‖ ^ 2 + σ ^ 2 * d / 2))) := by
  have hρ : 0 ≤ 1 - α * h / 2 := by linarith
  have hc : 0 ≤ 3 * h * L ^ 2 / (4 * α) := by positivity
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal
    (confl1_pt (σ := σ) hLip hC hα hh hhL hαh u v ζ)).trans ?_
  have hint : Integrable (fun ζ : SDEState d => (1 - α * h / 2) * ‖v - u‖ ^ 2
      + 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2) (gaussInc d (h / 2)) :=
    (integrable_const _).add ((integrable_norm_affine_sq_gaussInc' (h / 2) _ σ).const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ζ => by
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_add (integrable_const _) ((integrable_norm_affine_sq_gaussInc' (h / 2) _ σ).const_mul _),
    integral_const, integral_const_mul, integral_norm_add_sq_gaussInc (h / 2) (by linarith)]
  simp only [probReal_univ, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h / 2)]
  ring

/-- Pair chain: fine chain of step `h/2` from `x` driven by `z`, coarse chain of step `h` from `y`
driven by `pairN z`. One step of the recursion for the squared gap. -/
theorem confl1_step (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1)
    (x y : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ∫⁻ z, ENNReal.ofReal ((1 - α * h / 2) * ‖eulerSeq b σ h y (pairN z) n
          - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2
          + h ^ 2 * (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2
            + σ ^ 2 * d / 2))) ∂noiseLaw d (h / 2) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hF : Measurable (fun z : ℕ → SDEState d =>
      ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (((((measurable_eulerSeq_z b σ h hbm y (n + 1)).comp
      measurable_pairN).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2)
  unfold noiseLaw at *
  rw [lintegral_splice _ (2 * n) _ hF]
  refine lintegral_mono fun z => ?_
  set v := eulerSeq b σ h y (pairN z) n with hv
  set u := eulerSeq b σ (h / 2) x z (2 * n) with hu
  have key : ∀ z' : ℕ → SDEState d,
      eulerSeq b σ h y (pairN (splice (2 * n) z z')) (n + 1)
        - eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * (n + 1))
      = (v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • z' 0) := by
    intro z'
    have e1 : eulerSeq b σ h y (pairN (splice (2 * n) z z')) n = v := by
      rw [pairN_splice]; exact eulerSeq_splice_le b σ h y n _ _ n le_rfl
    have e2 : eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * n) = u :=
      eulerSeq_splice_le b σ (h / 2) x (2 * n) z z' (2 * n) le_rfl
    have s0 : splice (2 * n) z z' (2 * n) = z' 0 := by simp [splice]
    have s1 : splice (2 * n) z z' (2 * n + 1) = z' 1 := by simp [splice]
    have hp : pairN (splice (2 * n) z z') n = z' 0 + z' 1 := by
      simp only [pairN]; rw [s0, s1]
    rw [eulerSeq_succ, e1, hp, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, eulerSeq_succ,
      eulerSeq_succ, e2, s0, s1]
    simp only [smul_add]
    abel
  simp_rw [key]
  rw [lintegral_eval_zero _ (fun ζ => ENNReal.ofReal (‖(v + h • b v) - (u + (h / 2) • b u)
      - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2)) (by fun_prop)]
  exact confl1_one_step (σ := σ) hLip hC hα hh hhL hαh u v

/-- Integrated drift moment along the fine chain. -/
theorem confl1_beta_integral (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2))
    (x xs : SDEState d) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z k)‖ ^ 2
        + σ ^ 2 * d / 2)) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  set c1 := 3 * L ^ 2 / (4 * α) * (h / 4) with hc1
  set c0 := 3 * L ^ 2 / (4 * α) * (σ ^ 2 * d / 2) with hc0
  have hc10 : 0 ≤ c1 := by positivity
  have hc00 : 0 ≤ c0 := by positivity
  have hmom := eulerSeq_moment b σ (h / 2) hLip hC hα hαL (by linarith)
    (by linarith) x xs k
  have hpt : ∀ z : ℕ → SDEState d,
      ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z k)‖ ^ 2
        + σ ^ 2 * d / 2))
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0)
        + ENNReal.ofReal (c1 * (2 * L ^ 2)) * ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set X := eulerSeq b σ (h / 2) x z k
    have hb : ‖b X‖ ^ 2 ≤ 2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 * ‖X - xs‖ ^ 2 := by
      have h1 := hLip X xs
      have h2 : ‖b X‖ ≤ ‖b xs‖ + L * ‖X - xs‖ := by
        have := norm_le_insert' (b X) (b xs)
        linarith [norm_sub_rev (b X) (b xs)]
      have h3 : 0 ≤ L * ‖X - xs‖ := (norm_nonneg _).trans h1
      nlinarith [sq_nonneg (‖b xs‖ - L * ‖X - xs‖), norm_nonneg (b X), norm_nonneg (b xs)]
    have e : 3 * L ^ 2 / (4 * α) * (h / 4 * ‖b X‖ ^ 2 + σ ^ 2 * d / 2) = c1 * ‖b X‖ ^ 2 + c0 := by
      rw [hc1, hc0]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hb hc10]
  have hmX : Measurable fun z => ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_eulerSeq_z b σ (h / 2) hbm x k).sub measurable_const).norm).pow_const 2)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmX]
  have hq0 : 0 ≤ 1 - α * (h / 2) / 2 := by
    have : α * h ≤ 1 := by
      have : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
      nlinarith
    nlinarith
  have hmom' : ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
      ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
        ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by gcongr
  refine hmom'.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : (1 - α * (h / 2) / 2) ^ k ≤ 1 := pow_le_one₀ hq0 (by nlinarith)
  have : ‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k ≤ ‖x - xs‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hq
  have e : 3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)
      = c1 * (2 * ‖b xs‖ ^ 2) + c0 + c1 * (2 * L ^ 2) *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
    rw [hc1, hc0]; ring
  rw [e]
  nlinarith [mul_nonneg hc10 hL2.le]

/-- Discrete confluence for `𝔞 = 1` on the canonical noise space, for the pair chain started at
`(x, y)`: `E|Ȳ^{h,y}_n − X̄^{h/2,x}_{2n}|² ≤ (1 − αh/2)^n |y − x|² + (2h/α) B`. -/
theorem confl1_canonical (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2))
    (x y xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) n
        - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal ((1 - α * h / 2) ^ n * ‖y - x‖ ^ 2 + 2 * h / α *
          (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2))) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
  have hαh : α * h ≤ 1 := by nlinarith
  set Bb := 3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2) with hBb
  have hB0 : 0 ≤ Bb := by positivity
  have hρ : 0 ≤ 1 - α * h / 2 := by linarith
  induction n with
  | zero =>
    simp only [eulerSeq_zero, pow_zero, one_mul, Nat.mul_zero, lintegral_const, measure_univ,
      mul_one]
    exact ENNReal.ofReal_le_ofReal (by have : 0 ≤ 2 * h / α * Bb := by positivity
                                       linarith)
  | succ n ih =>
    refine (confl1_step (σ := σ) hLip hC hα hh hhL hαh x y n).trans ?_
    have hm1 : Measurable (fun z : ℕ → SDEState d => ENNReal.ofReal ((1 - α * h / 2) *
        ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((((((measurable_eulerSeq_z b σ h hbm y n).comp
        measurable_pairN).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2).const_mul _)
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal ((1 - α * h / 2) *
          ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)
          + ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (3 * L ^ 2 / (4 * α) *
              (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2 + σ ^ 2 * d / 2)))
            ∂noiseLaw d (h / 2) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (
          ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
          + ENNReal.ofReal (h ^ 2) * ∫⁻ z, ENNReal.ofReal (3 * L ^ 2 / (4 * α) *
              (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2 + σ ^ 2 * d / 2))
              ∂noiseLaw d (h / 2) := by
          rw [lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul hρ]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal ((1 - α * h / 2) ^ n * ‖y - x‖ ^ 2
            + 2 * h / α * Bb) + ENNReal.ofReal (h ^ 2) * ENNReal.ofReal Bb := by
          gcongr
          exact confl1_beta_integral (σ := σ) hLip hC hα hαL hh hhα x xs (2 * n)
      _ = ENNReal.ofReal ((1 - α * h / 2) ^ (n + 1) * ‖y - x‖ ^ 2 + 2 * h / α * Bb) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring

end

end

section
open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal
open MLLangevin.ConvexA2

theorem eulerChain_eq_eulerSeq {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x
      (fun k => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain]; dsimp only; rw [ih]; rfl

theorem incr_pair {Ω : Type*} {d : ℕ} (W : ℝ≥0 → Ω → SDEState d) (γ : ℝ) (ω : Ω) (k : ℕ) :
    W (((k + 1 : ℕ) : ℝ) * γ).toNNReal ω - W (((k : ℕ) : ℝ) * γ).toNNReal ω
      = (W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω - W (((2 * k : ℕ) : ℝ) * (γ / 2)).toNNReal ω)
        + (W (((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω
          - W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω) := by
  have e1 : ((k + 1 : ℕ) : ℝ) * γ = ((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  have e2 : ((k : ℕ) : ℝ) * γ = ((2 * k : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  rw [e1, e2]; abel

theorem eLpNorm_two_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (f : α → SDEState d) (M : ℝ) (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    norm_cast
  simp_rw [e]
  calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num), Real.sqrt_eq_rpow]
        norm_num

/-- The grid increments of `W` with step `h`, as a sequence. -/
noncomputable def incr {Ω : Type*} {d : ℕ} (W : ℝ≥0 → Ω → SDEState d) (h : ℝ) (ω : Ω) :
    ℕ → SDEState d :=
  fun k => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω

theorem measurable_incr {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (h : ℝ) :
    Measurable (incr W h) :=
  measurable_pi_lambda _ fun _ => (hW.1 _).sub (hW.1 _)

theorem eulerChain_eq_incr {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x (incr W h ω) n :=
  eulerChain_eq_eulerSeq b σ h x W n ω

theorem eulerChain_coarse_eq {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x (pairN (incr W (h / 2) ω)) n := by
  rw [eulerChain_eq_eulerSeq]
  congr 1
  funext k
  rw [incr_pair W h ω k]
  rfl

theorem c2a1_le {d : ℕ} (b : SDEState d → SDEState d) (L α σ h : ℝ) (hα : 0 < α) (hαL : α ≤ L)
    (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (x₀ : SDEState d) :
    2 * h / α * (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 *
          (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2))
      ≤ h * (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
  have hB := sq_nonneg ‖b x₀‖
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- inner bound: h/4 (2|b|² + 2L² M²) + σ²d/2 ≤ |b|²/α + σ²d
  have i1 : h / 4 * (2 * ‖b x₀‖ ^ 2) ≤ ‖b x₀‖ ^ 2 / (4 * α) := by
    have : h ≤ 1 / (2 * α) := by
      have : α / (2 * L ^ 2) ≤ 1 / (2 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have : h / 4 * (2 * ‖b x₀‖ ^ 2) ≤ 1 / (2 * α) / 4 * (2 * ‖b x₀‖ ^ 2) := by gcongr
    calc _ ≤ 1 / (2 * α) / 4 * (2 * ‖b x₀‖ ^ 2) := this
      _ = _ := by field_simp
  have i2 : h / 4 * (2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
      + 2 * σ ^ 2 * d / α))) ≤ 3 * ‖b x₀‖ ^ 2 / (4 * α) + σ ^ 2 * d / 2 := by
    rw [sub_self, norm_zero]
    have hM : 0 ≤ (0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
      positivity
    have : h / 4 * (2 * L ^ 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α))) ≤ α / 4 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α)) := by
      have e : h / 4 * (2 * L ^ 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α))) = (h * L ^ 2) / 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α)) := by ring
      rw [e]
      have : h * L ^ 2 / 2 ≤ α / 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hM
    refine this.trans ?_
    have eq0 : α / 4 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))
        = α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)) + σ ^ 2 * d / 2 := by
      field_simp; ring
    rw [eq0]
    suffices α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)) ≤ 3 * ‖b x₀‖ ^ 2 / (4 * α) by linarith
    · skip
      have : α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) ≤ ‖b x₀‖ ^ 2 / (4 * α) := by
        rw [show α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) = ‖b x₀‖ ^ 2 * α / (4 * L ^ 2) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : α * α ≤ L ^ 2 := by nlinarith
        nlinarith
      have e2 : α / 4 * (‖b x₀‖ ^ 2 * (2 / α ^ 2)) = 2 * ‖b x₀‖ ^ 2 / (4 * α) := by
        field_simp
      have e3 : α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2))
          = α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) + α / 4 * (‖b x₀‖ ^ 2 * (2 / α ^ 2)) := by ring
      rw [e3, e2]
      have e4 : 3 * ‖b x₀‖ ^ 2 / (4 * α) = ‖b x₀‖ ^ 2 / (4 * α) + 2 * ‖b x₀‖ ^ 2 / (4 * α) := by ring
      linarith
  have hin : h / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2
      + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))) + σ ^ 2 * d / 2 ≤ ‖b x₀‖ ^ 2 / α + σ ^ 2 * d := by
    have e : ‖b x₀‖ ^ 2 / α = ‖b x₀‖ ^ 2 / (4 * α) + 3 * ‖b x₀‖ ^ 2 / (4 * α) := by
      field_simp; ring
    nlinarith
  calc _ ≤ 2 * h / α * (3 * L ^ 2 / (4 * α) * (‖b x₀‖ ^ 2 / α + σ ^ 2 * d)) := by gcongr
    _ = _ := by field_simp; ring

theorem h2_bound_omega {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (x₀ : SDEState d)
    (γ : ℝ) (hγ : 0 < γ) (hγα : γ ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => eulerChain b σ γ x₀ W n ω - eulerChain b σ (γ / 2) x₀ W (2 * n) ω) 2 P
      ≤ ENNReal.ofReal (Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt γ) := by
  set RHS := L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) with hRHS
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set I := incr W (γ / 2) with hI
  set F : (ℕ → SDEState d) → SDEState d := fun z =>
    eulerSeq b σ γ x₀ (pairN z) n - eulerSeq b σ (γ / 2) x₀ z (2 * n) with hF
  have hfun : (fun ω => eulerChain b σ γ x₀ W n ω - eulerChain b σ (γ / 2) x₀ W (2 * n) ω)
      = F ∘ I := by
    funext ω
    simp only [Function.comp_apply, hF, hI]
    rw [eulerChain_coarse_eq, eulerChain_eq_incr]
  have hImeas : Measurable I := measurable_incr hW _
  have hFm : Measurable F :=
    ((measurable_eulerSeq_z b σ γ hbm x₀ n).comp measurable_pairN).sub
      (measurable_eulerSeq_z b σ (γ / 2) hbm x₀ _)
  have hlaw : P.map I = noiseLaw d (γ / 2) :=
    brownian_grid_increments_iid P W hW (γ / 2) (by linarith)
  rw [hfun, ← eLpNorm_map_measure hFm.aestronglyMeasurable hImeas.aemeasurable, hlaw]
  have hconf := confl1_canonical (σ := σ) hLip hC hα hαL hγ hγα x₀ x₀ x₀ n
  set M := (1 - α * γ / 2) ^ n * ‖x₀ - x₀‖ ^ 2 + 2 * γ / α *
          (3 * L ^ 2 / (4 * α) * (γ / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 *
          (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)) with hM
  have h0 : ‖x₀ - x₀‖ ^ 2 = 0 := by simp
  have hMle : M ≤ γ * (3 / 2 * RHS) := by
    have := c2a1_le b L α σ γ hα hαL hγ hγα x₀
    rw [h0] at this
    rw [hM, h0, mul_zero, zero_add, hRHS]
    exact this
  have hM0 : 0 ≤ M := by rw [hM, h0, mul_zero, zero_add]; positivity
  refine (eLpNorm_two_le_of_lintegral F M hM0 hconf).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt M ≤ Real.sqrt (γ * (3 / 2 * RHS)) := Real.sqrt_le_sqrt hMle
    _ = Real.sqrt (3 / 2 * RHS) * Real.sqrt γ := by
        rw [Real.sqrt_mul hγ.le, mul_comm]

/-- Proposition 5.1 (iii), `𝔞 = 1`: (H₂) with `c₂² ≤ (3/2)(L²α⁻³|b(x₀)|² + L²σ²α⁻²d)`. -/
theorem proposition_5_1_iii_a1 : ∃ cu : ℝ, ∀ {d : ℕ} (_hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d)
    (_hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (_hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (_hC : CondC b α) (_hα : 0 < α) (_hαL : α ≤ L) (_hσ : 0 < σ) (x₀ : SDEState d)
    (η₀ : ℝ) (_hη₀ : 0 < η₀) (_hη₀' : η₀ ≤ min (α / (2 * L ^ 2)) (1 / 2)),
    ∃ c₂ : ℝ, H2 P b σ W x₀ η₀ 1 c₂ ∧
      c₂ ^ 2 ≤ cu * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ)) := by
  refine ⟨3 / 2, ?_⟩
  intro d hd Ω _ P _ W hW b L α σ hLip hC hα hαL hσ x₀ η₀ hη₀ hη₀'
  set RHS := L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) with hRHS
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hRpos : 0 < RHS := by
    have : 0 < L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) := by positivity
    have : 0 ≤ L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 := by positivity
    linarith
  refine ⟨Real.sqrt (3 / 2 * RHS), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
  swap
  · rw [Real.sq_sqrt (by linarith)]
  intro γ hγ hγη n
  have hγα : γ ≤ α / (2 * L ^ 2) := hγη.trans (hη₀'.trans (min_le_left _ _))
  refine (h2_bound_omega P W hW b L α σ hLip hC hα hαL x₀ γ hγ hγα n).trans (le_of_eq ?_)
  rw [show ((1 : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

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
open MLLangevin.ConvexA2

/-- Standing hypotheses for a level with coarse step `h`. -/
structure LHyp {d : ℕ} (b : SDEState d → SDEState d) (L α h : ℝ) : Prop where
  lip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖
  conv : CondC b α
  hα : 0 < α
  hαL : α ≤ L
  hα1 : α ≤ 1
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
  hh := by linarith [H.hh]
  hhα := by linarith [H.hhα, H.hh]
  hh1 := by linarith [H.hh1]

theorem LHyp.hbm (H : LHyp b L α h) : Measurable b := (continuous_of_normLip b H.lip).measurable

theorem upsilon1_ge (b : SDEState d → SDEState d) {σ α : ℝ} (x₀ : SDEState d) :
    1 ≤ Upsilon1Sq b σ α x₀ ∧ ‖b x₀‖ ^ 2 / α ^ 2 + σ ^ 2 * d / α ≤ Upsilon1Sq b σ α x₀ := by
  unfold Upsilon1Sq
  refine ⟨le_max_left _ _, le_trans (le_of_eq ?_) (le_max_right _ _)⟩
  ring

/-- The Euler moment constant is controlled by `Υ₁²`. -/
theorem M0_le_upsilon1 (b : SDEState d → SDEState d) {σ α L : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hαL : α ≤ L) (x₀ : SDEState d) :
    ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α ≤ 3 * Upsilon1Sq b σ α x₀ := by
  obtain ⟨h1, h2⟩ := upsilon1_ge b (σ := σ) (α := α) x₀
  have hLα : 1 / L ^ 2 ≤ 1 / α ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left hLα (sq_nonneg ‖b x₀‖)
  have e : ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α
      = ‖b x₀‖ ^ 2 * (1 / L ^ 2) + 2 * (‖b x₀‖ ^ 2 / α ^ 2 + σ ^ 2 * d / α) := by ring
  have e' : ‖b x₀‖ ^ 2 / α ^ 2 = ‖b x₀‖ ^ 2 * (1 / α ^ 2) := by ring
  have : 0 ≤ σ ^ 2 * d / α := by positivity
  rw [e]; rw [e'] at h2; nlinarith

/-- The confluence constant from a start `y`, relative to `Υ₁²` and `λ = L²/α`. -/
theorem confl1_const_le (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) :
    2 * h / α * (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 *
          (‖y - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2))
      ≤ h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀ + ‖y - x₀‖ ^ 2) := by
  have hα := H.hα
  have hL2 := H.L2pos
  have hM := M0_le_upsilon1 b hσ hα H.hαL x₀
  have hM0 : 0 ≤ ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α := by positivity
  obtain ⟨hU1, hU⟩ := upsilon1_ge b (σ := σ) (α := α) x₀
  set U := Upsilon1Sq b σ α x₀
  set M := ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α
  set Y := ‖y - x₀‖ ^ 2
  set B := ‖b x₀‖ ^ 2
  have hY : 0 ≤ Y := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hD : 0 ≤ σ ^ 2 * d := by positivity
  have hhL := H.hL2
  have hh := H.hh
  -- h ≤ 1/(2α)
  have hhα' : h * α ≤ 1 / 2 := by
    have : α ^ 2 ≤ L ^ 2 := by nlinarith [H.hαL]
    nlinarith
  set lam := L ^ 2 / α with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hhl : h * lam ≤ 1 / 2 := by rw [hlam, mul_div_assoc', div_le_iff₀ hα]; linarith
  have eL : 2 * h / α * (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * B + 2 * L ^ 2 * (Y + M))
          + σ ^ 2 * d / 2))
      = (h * lam) * (3 / 4 * (h * α) * (B / α ^ 2) + 3 / 4 * (h * lam) * (Y + M)
          + 3 / 4 * (σ ^ 2 * d / α)) := by
    rw [hlam]; field_simp; ring
  rw [eL]
  have hBa : 0 ≤ B / α ^ 2 := by positivity
  have hDa : 0 ≤ σ ^ 2 * d / α := by positivity
  have hhα0 : 0 ≤ h * α := by positivity
  have hhl0 : 0 ≤ h * lam := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hhl0
  have t1 : 3 / 4 * (h * α) * (B / α ^ 2) ≤ 3 / 8 * (B / α ^ 2) := by nlinarith
  have t2 : 3 / 4 * (h * lam) * (Y + M) ≤ 3 / 8 * (Y + M) := by
    have : 0 ≤ Y + M := by linarith
    nlinarith
  nlinarith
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
      ≤ h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀ + ‖y - x₀‖ ^ 2) := by
  have hc := confl1_canonical (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα y y x₀ n
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add] at hc
  have hb := confl1_const_le (σ := σ) H hσ x₀ y
  have hU := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hα := H.hα; have hh := H.hh
  refine integrable_and_le_of_lintegral
    (((measurable_coarse H y n).sub (measurable_fine H y (2 * n))).norm.pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (by positivity) (hc.trans (ENNReal.ofReal_le_ofReal hb))

/-- Coarse chain second moment, via the triangle inequality through the fine chain. -/
theorem coarse_moment (H : LHyp b L α h) (hσ : 0 < σ) (x₀ y : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h y (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 2 * (h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀ + ‖y - x₀‖ ^ 2))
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
      + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀ + ‖y - x₀‖ ^ 2)) := by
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

theorem LHyp.hlam' (H : LHyp b L α h) : 0 ≤ h * (L ^ 2 / α) := by
  have := H.hα; have := H.hh; positivity

/-- Coarse moment from `x₀`: `E|X^h_n − x₀|² ≤ 9 Υ₁²`. -/
theorem coarse_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ h x₀ (pairN z) n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 9 * Upsilon1Sq b σ α x₀ := by
  obtain ⟨i, hb⟩ := coarse_moment (σ := σ) H hσ x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_add]
  have hM := M0_le_upsilon1 b hσ H.hα H.hαL x₀
  have hU := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hl := H.hlam
  have := mul_le_mul_of_nonneg_right hl (by linarith : (0:ℝ) ≤ 3 * Upsilon1Sq b σ α x₀)
  nlinarith

theorem fine_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ‖eulerSeq b σ (h / 2) x₀ z n - x₀‖ ^ 2 ∂noiseLaw d (h / 2)
      ≤ 3 * Upsilon1Sq b σ α x₀ := by
  obtain ⟨i, hb⟩ := fine_moment (σ := σ) H x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact M0_le_upsilon1 b hσ H.hα H.hαL x₀

theorem levD_props (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m : ℕ) :
    Measurable (levD b σ h f x₀ m) ∧
    Integrable (fun z => levD b σ h f x₀ m z ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, levD b σ h f x₀ m z ^ 2 ∂noiseLaw d (h / 2)
      ≤ (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * (3 * Upsilon1Sq b σ α x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at bc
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
    _ ≤ (K : ℝ) ^ 2 * (h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀)) :=
        mul_le_mul_of_nonneg_left bc (by positivity)
    _ = _ := by ring

theorem boundA_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) :
    Integrable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Upsilon1Sq b σ α x₀
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 30 * ((K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * Upsilon1Sq b σ α x₀) := by
  obtain ⟨ic, bc⟩ := confl_int (σ := σ) H hσ x₀ x₀ m
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at bc
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon1Sq b σ α x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  set Q := (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) with hQ
  have hl0 := H.hlam'
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ z, ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Υ
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) ^ 2
      ≤ 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2
        + 6 * Q * Υ + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2 := fun z => by
    refine (add_sq_le_two _ _).trans (le_of_eq ?_)
    have hq : 0 ≤ h * (L ^ 2 / α) * (3 * Υ
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hq, norm_sub_rev (eulerSeq b σ (h / 2) x₀ z (2 * m))]
    rw [hQ]; ring
  have hmA : Measurable (fun z => ((K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m) - eulerSeq b σ h x₀ (pairN z) m‖
      + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Υ
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2))) ^ 2) := by
    have m1 := measurable_fine (σ := σ) H x₀ (2 * m)
    have m2 := measurable_coarse (σ := σ) H x₀ m
    fun_prop
  have iU : Integrable (fun z => 2 * (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ (pairN z) m
      - eulerSeq b σ (h / 2) x₀ z (2 * m)‖ ^ 2 + 6 * Q * Υ
        + 2 * Q * ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2) (noiseLaw d (h / 2)) :=
    ((ic.const_mul _).add (integrable_const _)).add (iW.const_mul _)
  have iA := iU.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨iA, (integral_mono iA iU hpt).trans ?_⟩
  rw [integral_lin3 ic iW]
  have h1 := mul_le_mul_of_nonneg_left bc (by positivity : (0:ℝ) ≤ 2 * (K : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left bW (by positivity : (0:ℝ) ≤ 2 * Q)
  have e1 : 2 * (K : ℝ) ^ 2 * (h * (L ^ 2 / α) * (3 * Υ)) = 6 * (Q * Υ) := by
    rw [hQ]; ring
  have e2 : 2 * Q * (9 * Υ) = 18 * (Q * Υ) := by ring
  have e3 : 6 * Q * Υ = 6 * (Q * Υ) := by ring
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  linarith

theorem boundB_sq (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (m : ℕ) (e : ℝ) :
    Integrable (fun z => ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, ((K : ℝ) * e * (‖eulerSeq b σ (h / 2) x₀ z (2 * m) - x₀‖
      + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖)) ^ 2 ∂noiseLaw d (h / 2)
      ≤ 24 * ((K : ℝ) ^ 2 * e ^ 2 * Upsilon1Sq b σ α x₀) := by
  obtain ⟨iX, bX⟩ := fine_moment0 (σ := σ) H hσ x₀ (2 * m)
  obtain ⟨iW, bW⟩ := coarse_moment0 (σ := σ) H hσ x₀ m
  set Υ := Upsilon1Sq b σ α x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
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
  have e1 : 2 * Q * (3 * Υ) = 6 * (Q * Υ) := by ring
  have e2 : 2 * Q * (9 * Υ) = 18 * (Q * Υ) := by ring
  have hQU : 0 ≤ Q * Υ := by positivity
  rw [e1] at h1; rw [e2] at h2
  have : 24 * ((K : ℝ) ^ 2 * e ^ 2 * Υ) = 24 * (Q * Υ) := by rw [hQ]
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
`|Cov(D_m, D_{m+k})| ≤ 10 K² Υ₁² c min(c, e^{−a h k})` for `c² ≥ hλ`, `λ = L²/α`, `a = α − hL²/2`. -/
theorem cov_levD (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : h * (L ^ 2 / α) ≤ c ^ 2) (m k : ℕ) :
    |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)
        - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2))
          * ∫ z, levD b σ h f x₀ (m + k) z ∂noiseLaw d (h / 2)|
      ≤ 10 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c
        * min c (Real.exp (-((α - h * L ^ 2 / 2) * h) * k)) := by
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
  set Υ := Upsilon1Sq b σ α x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  set ek := Real.exp (-((α - h * L ^ 2 / 2) * h) * k) with hek
  have hek0 : 0 ≤ ek := (Real.exp_pos _).le
  have hφm : Measurable (fun z => phiK b σ h f k (Sm z)) :=
    (measurable_phiK (σ := σ) H hf k).comp
      ((measurable_fine H x₀ (2 * m)).prodMk (measurable_coarse H x₀ m))
  obtain ⟨iA, bA⟩ := boundA_sq (K := K) (σ := σ) H hσ x₀ m
  obtain ⟨iB, bB⟩ := boundB_sq (K := K) (σ := σ) H hσ x₀ m ek
  have hgA : ∀ z, |phiK b σ h f k (Sm z) - 0| ≤ (K : ℝ) * ‖eulerSeq b σ (h / 2) x₀ z (2 * m)
      - eulerSeq b σ h x₀ (pairN z) m‖ + K * Real.sqrt (h * (L ^ 2 / α) * (3 * Υ
        + ‖eulerSeq b σ h x₀ (pairN z) m - x₀‖ ^ 2)) := fun z => by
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
  have hl0 : 0 ≤ h * lam := H.hlam'
  have hKU : 0 ≤ (K : ℝ) ^ 2 * Υ := by positivity
  have cA' := cA.trans (sqrt_mul_sqrt_le bDm bA (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 10 * ((K : ℝ) ^ 2 * (h * lam) * Υ)) (by
      have e : (K : ℝ) ^ 2 * (h * lam) * (3 * Υ) * (30 * ((K : ℝ) ^ 2 * (h * lam) * Υ))
          = 90 * ((K : ℝ) ^ 2 * (h * lam) * Υ) ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg ((K : ℝ) ^ 2 * (h * lam) * Υ)]))
  have cB' := cB.trans (sqrt_mul_sqrt_le bDm bB (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 9 * ((K : ℝ) ^ 2 * Υ * c * ek)) (by
      have e : (K : ℝ) ^ 2 * (h * lam) * (3 * Υ) * (24 * ((K : ℝ) ^ 2 * ek ^ 2 * Υ))
          = 72 * (((K : ℝ) ^ 2 * Υ * ek) ^ 2 * (h * lam)) := by ring
      have e2 : (9 * ((K : ℝ) ^ 2 * Υ * c * ek)) ^ 2 = 81 * (((K : ℝ) ^ 2 * Υ * ek) ^ 2 * c ^ 2) := by
        ring
      rw [e, e2]
      have := mul_le_mul_of_nonneg_left hc (sq_nonneg ((K : ℝ) ^ 2 * Υ * ek))
      nlinarith [sq_nonneg ((K : ℝ) ^ 2 * Υ * ek), mul_nonneg (sq_nonneg ((K : ℝ) ^ 2 * Υ * ek)) hl0]))
  rcases le_total c ek with hle | hle
  · rw [min_eq_left hle]
    refine cA'.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 10 * ((K : ℝ) ^ 2 * Υ))
    have e1 : 10 * ((K : ℝ) ^ 2 * (h * lam) * Υ) = 10 * ((K : ℝ) ^ 2 * Υ) * (h * lam) := by ring
    have e2 : 10 * (K : ℝ) ^ 2 * Υ * c * c = 10 * ((K : ℝ) ^ 2 * Υ) * c ^ 2 := by ring
    rw [e1, e2]; exact h1
  · rw [min_eq_right hle]
    refine cB'.trans ?_
    have : 0 ≤ (K : ℝ) ^ 2 * Υ * c * ek := by positivity
    have e2 : 10 * (K : ℝ) ^ 2 * Υ * c * ek = 10 * ((K : ℝ) ^ 2 * Υ * c * ek) := by ring
    rw [e2]; linarith

/-- `Σ_{k<N} min(c, e^{−xk}) ≤ c(4 + 2 log(1/c))/x` for `0 < c ≤ 1`, `0 < x ≤ 1`. -/
theorem sum_min_exp_le' (c x : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, min c (Real.exp (-x * k)) ≤ c * (4 + 2 * Real.log (1 / c)) / x := by
  set K₀ := ⌈Real.log (1 / c) / x⌉₊ with hK
  have hlog : Real.log (1 / c) / x ≤ K₀ := Nat.le_ceil _
  have hl0 : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hK1 : (K₀ : ℝ) < Real.log (1 / c) / x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hterm : ∀ k : ℕ, min c (Real.exp (-x * k))
      ≤ (if k < K₀ then c else 0) + c * Real.exp (-x * ((k - K₀ : ℕ) : ℝ)) := by
    intro k
    by_cases hk : k < K₀
    · simp only [hk, if_true]
      have : 0 ≤ c * Real.exp (-x * ((k - K₀ : ℕ) : ℝ)) := by positivity
      linarith [min_le_left c (Real.exp (-x * k))]
    · simp only [hk, if_false, zero_add]
      push Not at hk
      refine (min_le_right _ _).trans ?_
      have hk' : ((k - K₀ : ℕ) : ℝ) = k - K₀ := by rw [Nat.cast_sub hk]
      rw [hk']
      have hexp : Real.exp (-x * K₀) ≤ c := by
        have : Real.log (1 / c) ≤ x * K₀ := by
          rw [div_le_iff₀ hx] at hlog; linarith
        calc Real.exp (-x * K₀) ≤ Real.exp (-Real.log (1 / c)) := by
              apply Real.exp_le_exp.2; linarith
          _ = c := by rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
      calc Real.exp (-x * k) = Real.exp (-x * K₀) * Real.exp (-x * (k - K₀)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ c * Real.exp (-x * (k - K₀)) := by gcongr
  calc ∑ k ∈ Finset.range N, min c (Real.exp (-x * k))
      ≤ ∑ k ∈ Finset.range N, ((if k < K₀ then c else 0)
          + c * Real.exp (-x * ((k - K₀ : ℕ) : ℝ))) := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ ∑ k ∈ Finset.range (K₀ + N), (if k < K₀ then c else 0)
          + ∑ k ∈ Finset.range (K₀ + N), c * Real.exp (-x * ((k - K₀ : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
        intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    _ = K₀ * c + c * ∑ j ∈ Finset.range N, Real.exp (-x * j) + c * K₀ := by
        rw [Finset.sum_range_add, Finset.sum_range_add, Finset.mul_sum]
        have e1 : ∑ k ∈ Finset.range K₀, (if k < K₀ then c else 0) = K₀ * c := by
          rw [Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)]; simp
        have e2 : ∑ k ∈ Finset.range N, (if K₀ + k < K₀ then c else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        have e3 : ∑ k ∈ Finset.range K₀, c * Real.exp (-x * ((k - K₀ : ℕ) : ℝ)) = c * K₀ := by
          rw [Finset.sum_congr rfl fun k hk => by
            rw [show k - K₀ = 0 by have := Finset.mem_range.1 hk; omega]]
          simp [mul_comm]
        have e4 : ∑ k ∈ Finset.range N, c * Real.exp (-x * ((K₀ + k - K₀ : ℕ) : ℝ))
            = ∑ j ∈ Finset.range N, c * Real.exp (-x * j) := by
          refine Finset.sum_congr rfl fun k _ => by rw [show K₀ + k - K₀ = k by omega]
        rw [e1, e2, e3, e4]; ring
    _ ≤ c * (4 + 2 * Real.log (1 / c)) / x := by
        have hg := geom_sum_exp_le x hx N
        have h3 : c * ∑ j ∈ Finset.range N, Real.exp (-x * j) ≤ c * ((1 + x) / x) :=
          mul_le_mul_of_nonneg_left hg hc.le
        have h4 : (K₀ : ℝ) * c ≤ c * (Real.log (1 / c) / x) + c := by
          have : (K₀ : ℝ) * c < (Real.log (1 / c) / x + 1) * c := mul_lt_mul_of_pos_right hK1 hc
          linarith
        have e6 : c * (4 + 2 * Real.log (1 / c)) / x
            = 2 * (c * (Real.log (1 / c) / x)) + 4 * (c / x) := by field_simp; ring
        have e7 : c * ((1 + x) / x) = c / x + c := by field_simp
        have h5 : c ≤ c / x := by rw [le_div_iff₀ hx]; nlinarith
        rw [e6]; rw [e7] at h3
        nlinarith

/-- Variance of a weighted pathwise sum of level differences (`𝔞 = 1`): for weights
`0 ≤ w_n ≤ η` and `c ∈ (0, 1]` with `c² ≥ hL²/α`,
`Var(Σ_{n<N} w_n D_n) ≤ 27 η (Σ w) K² Υ₁² c² (4 + 2 log(1/c)) / (α h)`. -/
theorem var_level (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : h * (L ^ 2 / α) ≤ c ^ 2)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n z
        - ∫ y, ∑ n ∈ Finset.range N, w n * levD b σ h f x₀ n y ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 27 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
        * (4 + 2 * Real.log (1 / c)) / (α * h) := by
  set C := 10 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c with hC
  set a := α - h * L ^ 2 / 2 with ha
  have hU : 1 ≤ Upsilon1Sq b σ α x₀ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hC0 : 0 ≤ C := by positivity
  have hcov : ∀ m n, m ≤ n → |∫ z, levD b σ h f x₀ m z * levD b σ h f x₀ n z ∂noiseLaw d (h / 2)
      - (∫ z, levD b σ h f x₀ m z ∂noiseLaw d (h / 2)) * ∫ z, levD b σ h f x₀ n z ∂noiseLaw d (h / 2)|
      ≤ C * min c (Real.exp (-(a * h) * ((n - m : ℕ) : ℝ))) := fun m n hmn => by
    have := cov_levD (σ := σ) H hσ hf x₀ c hc0.le hc m (n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact this
  have hv := var_wsum_le N (levD b σ h f x₀) (fun n => (levD_props (σ := σ) H hσ hf x₀ n).1.aestronglyMeasurable)
    (fun n => (levD_props (σ := σ) H hσ hf x₀ n).2.1) w η hw0 hwη
    (fun k => C * min c (Real.exp (-(a * h) * (k : ℝ))))
    (fun k => mul_nonneg hC0 (le_min hc0.le (Real.exp_pos _).le)) hcov
  refine hv.trans ?_
  have ha0 : 3 * α / 4 ≤ a := by have := H.hL2; rw [ha]; linarith
  have hapos : 0 < a := by have := H.hα; linarith
  have hah : a * h ≤ 1 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    have : a * h ≤ α * h := mul_le_mul_of_nonneg_right (by rw [ha]; have := H.hL2; nlinarith [H.L2pos, H.hh]) H.hh.le
    linarith
  have hs := sum_min_exp_le' c (a * h) hc0 hc1 (mul_pos hapos H.hh) hah N
  rw [← Finset.mul_sum]
  have hlog : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
  have hη : 0 ≤ η := (hw0 0).trans (hwη 0)
  have hW : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw0 n
  have hh := H.hh
  have hα := H.hα
  have h1 : c * (4 + 2 * Real.log (1 / c)) / (a * h)
      ≤ c * (4 + 2 * Real.log (1 / c)) * (4 / (3 * α * h)) := by
    rw [div_le_iff₀ (mul_pos hapos hh)]
    have : 0 ≤ c * (4 + 2 * Real.log (1 / c)) := by positivity
    have e : c * (4 + 2 * Real.log (1 / c)) * (4 / (3 * α * h)) * (a * h)
        = c * (4 + 2 * Real.log (1 / c)) * (4 * a / (3 * α)) := by field_simp
    rw [e]
    have : 1 ≤ 4 * a / (3 * α) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  have hP : 0 ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C := by positivity
  calc 2 * η * (∑ n ∈ Finset.range N, w n) * (C * ∑ i ∈ Finset.range N, min c (Real.exp (-(a * h) * (i : ℝ))))
      = 2 * η * (∑ n ∈ Finset.range N, w n) * C * ∑ i ∈ Finset.range N, min c (Real.exp (-(a * h) * (i : ℝ))) := by ring
    _ ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * C * (c * (4 + 2 * Real.log (1 / c)) * (4 / (3 * α * h))) :=
        mul_le_mul_of_nonneg_left (hs.trans h1) hP
    _ = 80 / 3 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
        * (4 + 2 * Real.log (1 / c)) / (α * h)) := by
        rw [hC]; field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
            * (4 + 2 * Real.log (1 / c)) / (α * h) := by positivity
        have e2 : 27 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
            * (4 + 2 * Real.log (1 / c)) / (α * h)
            = 27 * (η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
            * (4 + 2 * Real.log (1 / c)) / (α * h)) := by ring
        rw [e2]; linarith

end cov

end level

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section level0
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ} {f : SDEState d → ℝ} {K : ℝ≥0}

/-- Expected centred `f`-value `k` steps ahead of the single chain started at `x`. -/
noncomputable def phi0 (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (k : ℕ) (x : SDEState d) : ℝ :=
  ∫ z, (f (eulerSeq b σ h x z k) - f x₀) ∂noiseLaw d h

theorem chain_moment0 (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2) (noiseLaw d h) ∧
    ∫ z, ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2 ∂noiseLaw d h ≤ 3 * Upsilon1Sq b σ α x₀ := by
  obtain ⟨i, hb⟩ := eulerSeq_sq_moment (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα x₀ x₀ n
  refine ⟨i, hb.trans ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact M0_le_upsilon1 b hσ H.hα H.hαL x₀

theorem int_chain (H : LHyp b L α h) (hf : LipschitzWith K f) (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ h x z n)) (noiseLaw d h) :=
  integrable_lip_eulerSeq H.lip H.conv H.hα H.hαL H.hh H.hhα hf x n

theorem measurable_phi0 (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (k : ℕ) :
    Measurable (phi0 b σ h f x₀ k) := by
  have hs : StronglyMeasurable (fun q : SDEState d × (ℕ → SDEState d) =>
      f (eulerSeq b σ h q.1 q.2 k) - f x₀) :=
    ((hf.continuous.measurable.comp (measurable_eulerSeq b σ h H.hbm k)).sub_const _).stronglyMeasurable
  exact (hs.integral_prod_right' (ν := noiseLaw d h)).measurable

theorem phi0_bound (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d) (k : ℕ)
    (x : SDEState d) :
    |phi0 b σ h f x₀ k x - phi0 b σ h f x₀ k x₀|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * ‖x - x₀‖ := by
  unfold phi0
  refine abs_integral_sub_le_const ((int_chain H hf x k).sub (integrable_const _))
    ((int_chain H hf x₀ k).sub (integrable_const _)) fun z => ?_
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_cancel_right]
  refine (lip_abs_le hf _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coarse_contract (σ := σ) H x x₀ z k) K.2

theorem cov_level0 (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (m k : ℕ) :
    |∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h
        - (∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) ∂noiseLaw d h)
          * ∫ z, (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h|
      ≤ 3 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
  let Sm : (ℕ → SDEState d) → SDEState d := fun z => eulerSeq b σ h x₀ z m
  let Sn : (ℕ → SDEState d) → SDEState d := fun z => eulerSeq b σ h x₀ z (m + k)
  let Ψ : SDEState d → (ℕ → SDEState d) → SDEState d := fun x z' => eulerSeq b σ h x z' k
  let F : SDEState d → ℝ := fun x => f x - f x₀
  have hSm : ∀ z z', Sm (splice m z z') = Sm z := fun z z' =>
    eulerSeq_splice_le b σ h x₀ m z z' m le_rfl
  have hSn : ∀ z z', Sn (splice m z z') = Ψ (Sm z) z' := fun z z' =>
    eulerSeq_splice_add b σ h x₀ m z z' k
  obtain ⟨iM, bM⟩ := chain_moment0 (σ := σ) H hσ x₀ m
  have hmS : ∀ n, Measurable (fun z => eulerSeq b σ h x₀ z n) := fun n =>
    measurable_eulerSeq_z b σ h H.hbm x₀ n
  have hD : ∀ n, Measurable (fun z => f (eulerSeq b σ h x₀ z n) - f x₀) := fun n =>
    (hf.continuous.measurable.comp (hmS n)).sub_const _
  have hD2 : ∀ n, Integrable (fun z => (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2) (noiseLaw d h) ∧
      ∫ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2 ∂noiseLaw d h
        ≤ (K : ℝ) ^ 2 * (3 * Upsilon1Sq b σ α x₀) := fun n => by
    obtain ⟨iM, bM⟩ := chain_moment0 (σ := σ) H hσ x₀ n
    have hpt : ∀ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2 ≤ (K : ℝ) ^ 2 * ‖eulerSeq b σ h x₀ z n - x₀‖ ^ 2 :=
      fun z => by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (lip_abs_le hf _ _) 2
    have i2 := (iM.const_mul ((K : ℝ) ^ 2)).mono' ((hD n).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨i2, (integral_mono i2 (iM.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left bM (by positivity)
  have hFG : Integrable (fun z => F (Sm z) * F (Sn z)) (noiseLaw d h) :=
    integrable_mul_of_sq (hD m).aestronglyMeasurable (hD (m + k)).aestronglyMeasurable
      (hD2 m).1 (hD2 (m + k)).1
  have hG : Integrable (fun z => F (Sn z)) (noiseLaw d h) :=
    integrable_of_sq (hD (m + k)).aestronglyMeasurable (hD2 (m + k)).1
  obtain ⟨e1, e2⟩ := integral_markov (gaussInc d h) m Sm Sn Ψ hSm hSn F F hFG hG
  have e1' : ∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z (m + k)) - f x₀)
      ∂noiseLaw d h = ∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * phi0 b σ h f x₀ k (Sm z) ∂noiseLaw d h :=
    e1
  have e2' : ∫ z, (f (eulerSeq b σ h x₀ z (m + k)) - f x₀) ∂noiseLaw d h
      = ∫ z, phi0 b σ h f x₀ k (Sm z) ∂noiseLaw d h := e2
  rw [e1', e2']
  set Υ := Upsilon1Sq b σ α x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  set ek := Real.exp (-((α - h * L ^ 2 / 2) * h) * k) with hek
  have hek0 : 0 ≤ ek := (Real.exp_pos _).le
  have hφm : Measurable (fun z => phi0 b σ h f x₀ k (Sm z)) :=
    (measurable_phi0 (σ := σ) H hf x₀ k).comp (hmS m)
  have hgB : ∀ z, |phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀|
      ≤ (K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖ := fun z => phi0_bound (σ := σ) H hf x₀ k _
  have iB : Integrable (fun z => ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2) (noiseLaw d h) := by
    simp_rw [mul_pow]; exact iM.const_mul _
  have bB : ∫ z, ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2 ∂noiseLaw d h
      ≤ (K : ℝ) ^ 2 * ek ^ 2 * (3 * Υ) := by
    simp_rw [mul_pow]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left bM (by positivity)
  have hφ2 : Integrable (fun z => phi0 b σ h f x₀ k (Sm z) ^ 2) (noiseLaw d h) := by
    have i1 : Integrable (fun z => 2 * ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2
        + 2 * phi0 b σ h f x₀ k x₀ ^ 2) (noiseLaw d h) :=
      (iB.const_mul 2).add (integrable_const _)
    refine i1.mono' (hφm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hgB z
    have h2 : (phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀) ^ 2
        ≤ ((K : ℝ) * ek * ‖eulerSeq b σ h x₀ z m - x₀‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have := add_sq_le_two (phi0 b σ h f x₀ k (Sm z) - phi0 b σ h f x₀ k x₀) (phi0 b σ h f x₀ k x₀)
    rw [sub_add_cancel] at this
    linarith
  have cB := abs_cov_le _ (hD m).aestronglyMeasurable hφm.aestronglyMeasurable (hD2 m).1 hφ2 iB hgB
  refine cB.trans (sqrt_mul_sqrt_le (hD2 m).2 bB (by positivity) (by positivity)
    (by positivity : (0:ℝ) ≤ 3 * (K : ℝ) ^ 2 * Υ * ek) (le_of_eq (by ring)))

/-- Variance of the level-0 weighted sum: `Var(Σ w_n f(X_n)) ≤ 20 η (Σ w) K² Υ / (α h)`. -/
theorem var_level0 (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ z n)
        - ∫ y, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n) ∂noiseLaw d h) ^ 2 ∂noiseLaw d h
      ≤ 12 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ / (α * h) := by
  set a := α - h * L ^ 2 / 2 with ha
  set Υ := Upsilon1Sq b σ α x₀ with hΥ
  have hU : 1 ≤ Υ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  -- shift by the constant f x₀
  have hint : ∀ n, Integrable (fun z => f (eulerSeq b σ h x₀ z n)) (noiseLaw d h) := fun n =>
    int_chain H hf x₀ n
  have hS : Integrable (fun y => ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n)) (noiseLaw d h) :=
    integrable_finsetSum _ fun n _ => (hint n).const_mul _
  have eq : ∀ z, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ z n)
      - ∫ y, ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n) ∂noiseLaw d h
      = ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ z n) - f x₀)
      - ∫ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ y n) - f x₀) ∂noiseLaw d h := by
    intro z
    have e1 : ∀ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ h x₀ y n) - f x₀)
        = ∑ n ∈ Finset.range N, w n * f (eulerSeq b σ h x₀ y n)
          - (∑ n ∈ Finset.range N, w n) * f x₀ := fun y => by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; funext n; ring
    simp_rw [e1]
    rw [integral_sub hS (integrable_const _), integral_const]; simp
  simp_rw [eq]
  have hmS : ∀ n, Measurable (fun z => eulerSeq b σ h x₀ z n) := fun n =>
    measurable_eulerSeq_z b σ h H.hbm x₀ n
  have hD2 : ∀ n, Integrable (fun z => (f (eulerSeq b σ h x₀ z n) - f x₀) ^ 2) (noiseLaw d h) :=
    fun n => by
      obtain ⟨iM, -⟩ := chain_moment0 (σ := σ) H hσ x₀ n
      refine (iM.const_mul ((K : ℝ) ^ 2)).mono'
        (((hf.continuous.measurable.comp (hmS n)).sub_const _).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (lip_abs_le hf _ _) 2
  have hcov : ∀ m n, m ≤ n → |∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) * (f (eulerSeq b σ h x₀ z n) - f x₀)
      ∂noiseLaw d h - (∫ z, (f (eulerSeq b σ h x₀ z m) - f x₀) ∂noiseLaw d h)
        * ∫ z, (f (eulerSeq b σ h x₀ z n) - f x₀) ∂noiseLaw d h|
      ≤ 3 * (K : ℝ) ^ 2 * Υ * Real.exp (-(a * h) * ((n - m : ℕ) : ℝ)) := fun m n hmn => by
    have := cov_level0 (σ := σ) H hσ hf x₀ m (n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact this
  have hv := var_wsum_le N (fun n z => f (eulerSeq b σ h x₀ z n) - f x₀)
    (fun n => ((hf.continuous.measurable.comp (hmS n)).sub_const _).aestronglyMeasurable)
    hD2 w η hw0 hwη (fun k => 3 * (K : ℝ) ^ 2 * Υ * Real.exp (-(a * h) * (k : ℝ)))
    (fun k => by have := (Real.exp_pos (-(a * h) * (k : ℝ))).le; positivity) hcov
  refine hv.trans ?_
  have ha0 : 3 * α / 4 ≤ a := by have := H.hL2; rw [ha]; linarith
  have hapos : 0 < a := by have := H.hα; linarith
  have hah0 : 0 < a * h := mul_pos hapos H.hh
  have hgs := geom_sum_exp_le (a * h) hah0 N
  rw [← Finset.mul_sum]
  have hη : 0 ≤ η := (hw0 0).trans (hwη 0)
  have hW : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw0 n
  have hah1 : a * h ≤ 1 / 2 := by
    have := mul_le_mul H.hα1 H.hh1 H.hh.le zero_le_one
    have : a * h ≤ α * h := mul_le_mul_of_nonneg_right (by rw [ha]; nlinarith [H.L2pos, H.hh]) H.hh.le
    linarith
  have h1 : (1 + a * h) / (a * h) ≤ 2 / (α * h) := by
    rw [div_le_div_iff₀ hah0 (mul_pos H.hα H.hh)]
    have h0 : 0 < α * h := mul_pos H.hα H.hh
    have p1 : (1 + a * h) * (α * h) ≤ (3 / 2) * (α * h) :=
      mul_le_mul_of_nonneg_right (by linarith) h0.le
    have p2 : 3 * α / 4 * h ≤ a * h := mul_le_mul_of_nonneg_right ha0 H.hh.le
    nlinarith
  have hP : 0 ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * (3 * (K : ℝ) ^ 2 * Υ) := by positivity
  calc 2 * η * (∑ n ∈ Finset.range N, w n) * (3 * (K : ℝ) ^ 2 * Υ
        * ∑ i ∈ Finset.range N, Real.exp (-(a * h) * (i : ℝ)))
      = 2 * η * (∑ n ∈ Finset.range N, w n) * (3 * (K : ℝ) ^ 2 * Υ)
        * ∑ i ∈ Finset.range N, Real.exp (-(a * h) * (i : ℝ)) := by ring
    _ ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * (3 * (K : ℝ) ^ 2 * Υ) * (2 / (α * h)) :=
        mul_le_mul_of_nonneg_left (hgs.trans h1) hP
    _ = _ := by ring

end level0

end

section
open MeasureTheory

/-- Weight of the index `n` in the time average over `[τ, T]` with grid step `h`. -/
noncomputable def stepW (h τ T : ℝ) (n : ℕ) : ℝ :=
  ∫ s in τ..T, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0)

theorem measurable_floor_div (h : ℝ) : Measurable (fun s : ℝ => ⌊s / h⌋₊) :=
  Nat.measurable_floor.comp (measurable_id.div_const h)

theorem intervalIntegrable_ind (h τ T : ℝ) (n : ℕ) :
    IntervalIntegrable (fun s : ℝ => if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) volume τ T := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ (Filter.Eventually.of_forall fun s => ?_)
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    exact measurable_floor_div h (measurableSet_singleton n)
  · simp only; split_ifs <;> simp

/-- A time integral of a function of `⌊s/h⌋` is a weighted sum. -/
theorem step_integral (g : ℕ → ℝ) {h τ T : ℝ} (hh : 0 < h) (hτT : τ ≤ T) :
    ∫ s in τ..T, g ⌊s / h⌋₊
      = ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * g n := by
  set N := ⌊T / h⌋₊ + 1 with hN
  have hpt : ∀ s ∈ Set.uIcc τ T, g ⌊s / h⌋₊
      = ∑ n ∈ Finset.range N, (if ⌊s / h⌋₊ = n then (1 : ℝ) else 0) * g n := by
    intro s hs
    rw [Set.uIcc_of_le hτT] at hs
    have hlt : ⌊s / h⌋₊ < N := by
      rw [hN, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right hs.2 hh.le)
    rw [Finset.sum_eq_single ⌊s / h⌋₊]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 hlt) hn
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_mul_const]; rfl
  · intro n _
    exact (intervalIntegrable_ind h τ T n).mul_const _

theorem stepW_nonneg {h τ T : ℝ} (hτT : τ ≤ T) (n : ℕ) : 0 ≤ stepW h τ T n :=
  intervalIntegral.integral_nonneg hτT fun s _ => by split_ifs <;> norm_num

theorem stepW_le {h τ T : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (n : ℕ) :
    stepW h τ T n ≤ h := by
  unfold stepW
  rw [intervalIntegral.integral_of_le hτT]
  have e : (fun s : ℝ => if ⌊s / h⌋₊ = n then (1 : ℝ) else 0)
      = Set.indicator {s : ℝ | ⌊s / h⌋₊ = n} (fun _ => (1 : ℝ)) := by
    funext s; simp [Set.indicator_apply]
  have hms : MeasurableSet {s : ℝ | ⌊s / h⌋₊ = n} := measurable_floor_div h (measurableSet_singleton n)
  rw [e, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
  have hsub : Set.Ioc τ T ∩ {s : ℝ | ⌊s / h⌋₊ = n} ⊆ Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) := by
    rintro s ⟨⟨hs1, -⟩, hs2⟩
    have hs0 : 0 ≤ s / h := div_nonneg (by linarith) hh.le
    simp only [Set.mem_setOf_eq] at hs2
    have h1 := Nat.floor_le hs0
    have h2 := Nat.lt_floor_add_one (s / h)
    rw [hs2] at h1 h2
    constructor
    · rw [← le_div_iff₀ hh]; exact h1
    · rw [← div_lt_iff₀ hh]; exact h2
  rw [Measure.real, Measure.restrict_apply hms, Set.inter_comm]
  have hfin : volume (Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h)) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  calc (volume (Set.Ioc τ T ∩ {s : ℝ | ⌊s / h⌋₊ = n})).toReal
      ≤ (volume (Set.Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = h := by rw [Real.volume_Ico, ENNReal.toReal_ofReal (by nlinarith)]; ring

theorem sum_stepW {h τ T : ℝ} (hh : 0 < h) (hτT : τ ≤ T) :
    ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n = T - τ := by
  have := step_integral (fun _ => (1 : ℝ)) hh hτT
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- Transient sum: `Σ w_n e^{−a h n} ≤ e^{a h} e^{−a τ} / a`. -/
theorem sum_stepW_exp_le {h τ T a : ℝ} (hh : 0 < h) (hτT : τ ≤ T) (ha : 0 < a) :
    ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * Real.exp (-(a * h) * n)
      ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / a := by
  rw [← step_integral (fun n => Real.exp (-(a * h) * n)) hh hτT]
  have hle : ∀ s : ℝ, Real.exp (-(a * h) * (⌊s / h⌋₊ : ℝ))
      ≤ Real.exp (a * h) * Real.exp (-a * s) := by
    intro s
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : s / h < ⌊s / h⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : s < ((⌊s / h⌋₊ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h1
    nlinarith
  have hi1 : IntervalIntegrable (fun s => Real.exp (a * h) * Real.exp (-a * s)) volume τ T :=
    (by fun_prop : Continuous fun s => Real.exp (a * h) * Real.exp (-a * s)).intervalIntegrable _ _
  have hmf : Measurable (fun s : ℝ => ((⌊s / h⌋₊ : ℕ) : ℝ)) :=
    measurable_from_nat.comp (measurable_floor_div h)
  have hi0 : IntervalIntegrable (fun s : ℝ => Real.exp (-(a * h) * (⌊s / h⌋₊ : ℝ))) volume τ T := by
    refine hi1.mono_fun' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (Real.measurable_exp.comp (measurable_const.mul hmf)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle s
  refine (intervalIntegral.integral_mono_on hτT hi0 hi1 fun s _ => hle s).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hexp : ∫ s in τ..T, Real.exp (-a * s) = (Real.exp (-(a * τ)) - Real.exp (-(a * T))) / a := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : -a ≠ 0),
      integral_exp, smul_eq_mul]
    field_simp; ring_nf
  rw [hexp, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ ha.le
  have := Real.exp_pos (-(a * T))
  have := Real.exp_pos (a * h)
  nlinarith

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

section avg
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ} {f : SDEState d → ℝ} {K : ℝ≥0}

/-- Level-`r` time average on the canonical space (coarse step `h`, fine step `h/2`). -/
noncomputable def levAvg (b : SDEState d → SDEState d) (σ : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (h τ T : ℝ) (z : ℕ → SDEState d) : ℝ :=
  (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * levD b σ h f x₀ n z

/-- Level-`0` time average on the canonical space (step `h`). -/
noncomputable def lev0Avg (b : SDEState d → SDEState d) (σ : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (h τ T : ℝ) (z : ℕ → SDEState d) : ℝ :=
  (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n * f (eulerSeq b σ h x₀ z n)

theorem var_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (c : ℝ) (S : Ω → ℝ) :
    ∫ z, (c * S z - ∫ y, c * S y ∂μ) ^ 2 ∂μ = c ^ 2 * ∫ z, (S z - ∫ y, S y ∂μ) ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1; funext z
  rw [integral_const_mul]; ring

theorem var_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : h * (L ^ 2 / α) ≤ c ^ 2)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ z, (levAvg b σ f x₀ h τ T z - ∫ y, levAvg b σ f x₀ h τ T y ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 27 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2
        * (4 + 2 * Real.log (1 / c)) / (α * (T - τ)) := by
  unfold levAvg
  rw [var_const_mul]
  have hv := var_level (σ := σ) H hσ hf x₀ c hc0 hc1 hc (⌊T / h⌋₊ + 1) (stepW h τ T) h
    (fun n => stepW_nonneg hτT.le n) (fun n => stepW_le H.hh hτ hτT.le n)
  rw [sum_stepW H.hh hτT.le] at hv
  have hTτ : 0 < T - τ := by linarith
  have hc' : 0 ≤ (T - τ)⁻¹ ^ 2 := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hv hc').trans (le_of_eq ?_)
  have := H.hh; have := H.hα
  field_simp

theorem var_lev0Avg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ z, (lev0Avg b σ f x₀ h τ T z - ∫ y, lev0Avg b σ f x₀ h τ T y ∂noiseLaw d h) ^ 2 ∂noiseLaw d h
      ≤ 12 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ / (α * (T - τ)) := by
  unfold lev0Avg
  rw [var_const_mul]
  have hv := var_level0 (σ := σ) H hσ hf x₀ (⌊T / h⌋₊ + 1) (stepW h τ T) h
    (fun n => stepW_nonneg hτT.le n) (fun n => stepW_le H.hh hτ hτT.le n)
  rw [sum_stepW H.hh hτT.le] at hv
  have hTτ : 0 < T - τ := by linarith
  have hc : 0 ≤ (T - τ)⁻¹ ^ 2 := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hv hc).trans (le_of_eq ?_)
  have := H.hh; have := H.hα
  field_simp

/-- Crude second-moment bound for a level average (used at the finest level). -/
theorem sq_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    Integrable (fun z => levAvg b σ f x₀ h τ T z ^ 2) (noiseLaw d (h / 2)) ∧
    ∫ z, levAvg b σ f x₀ h τ T z ^ 2 ∂noiseLaw d (h / 2)
      ≤ (K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * (3 * Upsilon1Sq b σ α x₀) := by
  set N := ⌊T / h⌋₊ + 1
  have hTτ : 0 < T - τ := by linarith
  set p : ℕ → ℝ := fun n => (T - τ)⁻¹ * stepW h τ T n with hp
  have hp0 : ∀ n ∈ Finset.range N, 0 ≤ p n := fun n _ => mul_nonneg (by positivity) (stepW_nonneg hτT.le n)
  have hp1 : ∑ n ∈ Finset.range N, p n = 1 := by
    rw [← Finset.mul_sum, sum_stepW H.hh hτT.le]; field_simp
  have e : ∀ z, levAvg b σ f x₀ h τ T z = ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z := by
    intro z; unfold levAvg; rw [Finset.mul_sum]; congr 1; funext n; rw [hp]; ring
  have hJ : ∀ z, levAvg b σ f x₀ h τ T z ^ 2 ≤ ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z ^ 2 := by
    intro z; rw [e]
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hp0 hp1 (p := fun n => levD b σ h f x₀ n z)
      (fun n _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hm : ∀ n, Measurable (levD b σ h f x₀ n) := fun n => (levD_props (σ := σ) H hσ hf x₀ n).1
  have hi : Integrable (fun z => ∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z ^ 2) (noiseLaw d (h / 2)) :=
    integrable_finsetSum _ fun n _ => (levD_props (σ := σ) H hσ hf x₀ n).2.1.const_mul _
  have hmA : Measurable (fun z => levAvg b σ f x₀ h τ T z ^ 2) := by
    have : (fun z => levAvg b σ f x₀ h τ T z ^ 2)
        = fun z => (∑ n ∈ Finset.range N, p n * levD b σ h f x₀ n z) ^ 2 := funext fun z => by rw [e]
    rw [this]
    exact (Finset.measurable_sum _ fun n _ => (hm n).const_mul _).pow_const 2
  have iA : Integrable (fun z => levAvg b σ f x₀ h τ T z ^ 2) (noiseLaw d (h / 2)) :=
    hi.mono' hmA.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hJ z)
  refine ⟨iA, (integral_mono iA hi hJ).trans ?_⟩
  rw [integral_finsetSum _ fun n _ => (levD_props (σ := σ) H hσ hf x₀ n).2.1.const_mul _]
  calc ∑ n ∈ Finset.range N, ∫ z, p n * levD b σ h f x₀ n z ^ 2 ∂noiseLaw d (h / 2)
      ≤ ∑ n ∈ Finset.range N, p n * ((K : ℝ) ^ 2 * (h * (L ^ 2 / α)) * (3 * Upsilon1Sq b σ α x₀)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (levD_props (σ := σ) H hσ hf x₀ n).2.2 (hp0 n hn)
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

end avg

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

section bias
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

theorem incr_law1 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (h : ℝ) (hh : 0 < h) :
    P.map (incr W h) = noiseLaw d h :=
  brownian_grid_increments_iid P W hW h hh

theorem integral_incr1 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (hh : 0 < h) (g : (ℕ → SDEState d) → ℝ)
    (hg : AEStronglyMeasurable g (noiseLaw d h)) :
    ∫ ω, g (incr W h ω) ∂P = ∫ z, g z ∂noiseLaw d h := by
  rw [← incr_law1 hW h hh] at hg ⊢
  rw [integral_map (measurable_incr hW h).aemeasurable hg]

theorem integrable_incr1 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (hh : 0 < h) (g : (ℕ → SDEState d) → ℝ)
    (hg : AEStronglyMeasurable g (noiseLaw d h)) (hi : Integrable g (noiseLaw d h)) :
    Integrable (fun ω => g (incr W h ω)) P := by
  rw [← incr_law1 hW h hh] at hg hi
  exact (integrable_map_measure hg (measurable_incr hW h).aemeasurable).1 hi

/-- `m_h(n) = E f(X̄^{h,x₀}_n)` on the canonical space. -/
noncomputable def meanH (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (n : ℕ) : ℝ :=
  ∫ z, f (eulerSeq b σ h x₀ z n) ∂noiseLaw d h

/-- `ℓ_h = lim_n m_h(n)`. -/
noncomputable def ellH (b : SDEState d → SDEState d) (σ h : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) : ℝ :=
  limUnder atTop (meanH b σ h f x₀)

theorem sqrt_pow_le_exp (H : LHyp b L α h) (k : ℕ) :
    Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k ≤ Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
  have h1 := sqrt_le_exp_half (-2 * α * h + h ^ 2 * L ^ 2)
  rw [show 1 + (-2 * α * h + h ^ 2 * L ^ 2) = 1 - 2 * α * h + h ^ 2 * L ^ 2 by ring] at h1
  calc Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
      ≤ Real.exp ((-2 * α * h + h ^ 2 * L ^ 2) / 2) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 k
    _ = Real.exp (-((α - h * L ^ 2 / 2) * h) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem LHyp.q_lt_one (H : LHyp b L α h) : Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) < 1 := by
  have hL2 := H.L2pos
  rw [Real.sqrt_lt' one_pos]
  have := H.hhα
  rw [le_div_iff₀ (by positivity)] at this
  have h1 := mul_le_mul_of_nonneg_left this H.hh.le
  have h2 := mul_pos H.hα H.hh
  nlinarith

theorem ellH_spec (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f) (x₀ : SDEState d) :
    Tendsto (meanH b σ h f x₀) atTop (𝓝 (ellH b σ h f x₀)) ∧
    ∀ k : ℕ, |meanH b σ h f x₀ k - ellH b σ h f x₀|
      ≤ K * Real.exp (-((α - h * L ^ 2 / 2) * h) * k) * Real.sqrt (3 * Upsilon1Sq b σ α x₀) := by
  obtain ⟨ℓ, hℓ⟩ := ell_exists (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα hf x₀
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  have hq1 : q < 1 := H.q_lt_one
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have ht : Tendsto (meanH b σ h f x₀) atTop (𝓝 ℓ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (K : ℝ)).mul_const
      (Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))
    rw [mul_zero, zero_mul] at h0
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h0
    rw [Real.norm_eq_abs]; exact hℓ k
  have hlim : ellH b σ h f x₀ = ℓ := ht.limUnder_eq
  rw [hlim]
  refine ⟨ht, fun k => (hℓ k).trans ?_⟩
  have hM := M0_le_upsilon1 b hσ H.hα H.hαL x₀
  refine mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_pow_le_exp H k) K.2)
    (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _) (by positivity)

theorem meanH_eq_omega {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (n : ℕ) :
    meanH b σ h f x₀ n = ∫ ω, f (eulerChain b σ h x₀ W n ω) ∂P := by
  simp_rw [eulerChain_eq_incr]
  rw [integral_incr1 hW H.hh (fun z => f (eulerSeq b σ h x₀ z n))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).aestronglyMeasurable]
  rfl

theorem integrable_f_euler_omega {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hf : LipschitzWith K f) (x₀ : SDEState d)
    (n : ℕ) : Integrable (fun ω => f (eulerChain b σ h x₀ W n ω)) P := by
  simp_rw [eulerChain_eq_incr]
  exact integrable_incr1 hW H.hh (fun z => f (eulerSeq b σ h x₀ z n))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).aestronglyMeasurable
    (integrable_lip_eulerSeq H.lip H.conv H.hα H.hαL H.hh H.hhα hf x₀ n)

/-- Bias of the Euler limit against the invariant law: `|ℓ_h − π(f)| ≤ 4 K c √h`. -/
theorem ellH_sub_pi {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (x₀ : SDEState d)
    {Xs : SDEState d → ℝ≥0 → Ω → SDEState d} (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    {π : Measure (SDEState d)} [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π)
    (hf : LipschitzWith K f) (hfi : Integrable f π) :
    |ellH b σ h f x₀ - ∫ x, f x ∂π|
      ≤ K * (4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
                 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  set M := Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
  set E := 4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
                 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h with hE
  have hbd : ∀ n : ℕ, |meanH b σ h f x₀ n - ∫ x, f x ∂π| ≤ K * (q ^ n * M + E) := fun n =>
    euler_bias_pi_a1 hW b L α σ H.lip H.conv H.hα H.hαL Xs hXs π hinv hf hfi x₀ h H.hh H.hhα n
  have ht := (ellH_spec (σ := σ) H hσ hf x₀).1
  have h1 : Tendsto (fun n => |meanH b σ h f x₀ n - ∫ x, f x ∂π|) atTop
      (𝓝 |ellH b σ h f x₀ - ∫ x, f x ∂π|) := (ht.sub_const _).abs
  have h2 : Tendsto (fun n : ℕ => (K : ℝ) * (q ^ n * M + E)) atTop (𝓝 (K * (0 * M + E))) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) H.q_lt_one).mul_const M).add_const
      E)).const_mul _
  have := le_of_tendsto_of_tendsto' h1 h2 hbd
  rw [zero_mul, zero_add] at this
  exact this

end bias

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

/-- The least Lipschitz constant is a Lipschitz constant. -/
theorem lipConst_spec {d : ℕ} {f : SDEState d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    0 ≤ lipConst f ∧ LipschitzWith (lipConst f).toNNReal f := by
  obtain ⟨K, hK⟩ := hf
  set S := {K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} with hS
  have hKS : (K : ℝ) ∈ S := ⟨K.2, fun x y => by
    have := hK.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this⟩
  have hne : S.Nonempty := ⟨_, hKS⟩
  have hbdd : BddBelow S := ⟨0, fun k hk => hk.1⟩
  have h0 : 0 ≤ lipConst f := le_csInf hne fun k hk => hk.1
  refine ⟨h0, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ h0]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have : |f x - f y| / ‖x - y‖ ≤ lipConst f := le_csInf hne fun k hk => by
    rw [div_le_iff₀ hpos]; exact hk.2 x y
  rwa [div_le_iff₀ hpos] at this

theorem memLp_wsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : ℝ) (N : ℕ) (w : ℕ → ℝ) (g : ℕ → Ω → ℝ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hg2 : ∀ n, Integrable (fun x => g n x ^ 2) μ) :
    MemLp (fun x => c * ∑ n ∈ Finset.range N, w n * g n x) 2 μ := by
  have : ∀ n, MemLp (g n) 2 μ := fun n => (memLp_two_iff_integrable_sq (hg n)).2 (hg2 n)
  have hs : MemLp (fun x => ∑ n ∈ Finset.range N, w n * g n x) 2 μ :=
    memLp_finsetSum (Finset.range N) (f := fun n x => w n * g n x)
      (fun n _ => (this n).const_mul (w n))
  exact hs.const_mul c

section lev
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

theorem measurable_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) (τ T : ℝ) : Measurable (levAvg b σ f x₀ h τ T) := by
  unfold levAvg
  exact (Finset.measurable_sum _ fun n _ =>
    ((levD_props (σ := σ) H hσ hf x₀ n).1.const_mul _)).const_mul _

theorem measurable_lev0Avg (H : LHyp b L α h) (hf : LipschitzWith K f)
    (x₀ : SDEState d) (τ T : ℝ) : Measurable (lev0Avg b σ f x₀ h τ T) := by
  unfold lev0Avg
  exact (Finset.measurable_sum _ fun n _ =>
    ((hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).const_mul _)).const_mul _

theorem memLp_levAvg (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) (τ T : ℝ) : MemLp (levAvg b σ f x₀ h τ T) 2 (noiseLaw d (h / 2)) := by
  unfold levAvg
  exact memLp_wsum _ _ _ _ (fun n => (levD_props (σ := σ) H hσ hf x₀ n).1.aestronglyMeasurable)
    (fun n => (levD_props (σ := σ) H hσ hf x₀ n).2.1)

theorem memLp_lev0Avg (H : LHyp b L α h) (hf : LipschitzWith K f)
    (x₀ : SDEState d) (τ T : ℝ) : MemLp (lev0Avg b σ f x₀ h τ T) 2 (noiseLaw d h) := by
  unfold lev0Avg
  refine memLp_wsum _ _ _ (fun n z => f (eulerSeq b σ h x₀ z n))
    (fun n => (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h H.hbm x₀ n)).aestronglyMeasurable)
    (fun n => ?_)
  exact (lip_comp_sq hf (measurable_eulerSeq_z b σ h H.hbm x₀ n) x₀
    (eulerSeq_sq_moment (σ := σ) H.lip H.conv H.hα H.hαL H.hh H.hhα x₀ x₀ n).1).1

/-- Transfer of `L²`-membership and variance along the increments map. -/
theorem memLp_var_incr {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {η : ℝ} (hη : 0 < η) (g : (ℕ → SDEState d) → ℝ)
    (hgm : Measurable g) (hg : MemLp g 2 (noiseLaw d η)) :
    MemLp (fun ω => g (incr W η ω)) 2 P ∧
    variance (fun ω => g (incr W η ω)) P
      = ∫ z, (g z - ∫ y, g y ∂noiseLaw d η) ^ 2 ∂noiseLaw d η := by
  have hm := measurable_incr hW η
  have hmap := incr_law1 hW η hη
  have h1 : MemLp (fun ω => g (incr W η ω)) 2 P := by
    rw [← hmap] at hg
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hm.aemeasurable).1 hg
  refine ⟨h1, ?_⟩
  rw [variance_eq_integral (X := fun ω => g (incr W η ω)) (hgm.comp hm).aemeasurable]
  have e1 : ∫ ω, g (incr W η ω) ∂P = ∫ z, g z ∂noiseLaw d η :=
    integral_incr1 hW hη g hgm.aestronglyMeasurable
  rw [e1]
  exact integral_incr1 hW hη (fun z => (g z - ∫ y, g y ∂noiseLaw d η) ^ 2)
    ((hgm.sub_const _).pow_const 2).aestronglyMeasurable

/-- The level average on `Ω` written through the two Euler chains. -/
theorem levAvg_incr {W : ℝ≥0 → Ω → SDEState d} (x₀ : SDEState d) (τ T : ℝ) (ω : Ω) :
    levAvg b σ f x₀ h τ T (incr W (h / 2) ω)
      = (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n *
          (f (eulerChain b σ (h / 2) x₀ W (2 * n) ω) - f (eulerChain b σ h x₀ W n ω)) := by
  unfold levAvg levD
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eulerChain_eq_incr b σ (h / 2), eulerChain_coarse_eq b σ h]

theorem lev0Avg_incr {W : ℝ≥0 → Ω → SDEState d} (x₀ : SDEState d) (τ T : ℝ) (ω : Ω) :
    lev0Avg b σ f x₀ h τ T (incr W h ω)
      = (T - τ)⁻¹ * ∑ n ∈ Finset.range (⌊T / h⌋₊ + 1), stepW h τ T n *
          f (eulerChain b σ h x₀ W n ω) := by
  unfold lev0Avg
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eulerChain_eq_incr b σ h]

/-- Mean of a level average: `|E A − (ℓ_{h/2} − ℓ_h)| ≤ (T−τ)⁻¹ 2K√(3Υ₁²) e^{ah} e^{−aτ}/a`. -/
theorem level_mean {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    |∫ ω, levAvg b σ f x₀ h τ T (incr W (h / 2) ω) ∂P
        - (ellH b σ (h / 2) f x₀ - ellH b σ h f x₀)|
      ≤ (T - τ)⁻¹ * (2 * K * Real.sqrt (3 * Upsilon1Sq b σ α x₀)
          * (Real.exp ((α - h * L ^ 2 / 2) * h) * Real.exp (-((α - h * L ^ 2 / 2) * τ))
            / (α - h * L ^ 2 / 2))) := by
  simp_rw [levAvg_incr (f := f) (b := b) (σ := σ) (W := W) x₀ τ T]
  set N := ⌊T / h⌋₊ + 1
  set a := α - h * L ^ 2 / 2 with ha
  set w := stepW h τ T
  have Hh := H.half
  have hTτ : 0 < T - τ := by linarith
  have hw0 : ∀ n, 0 ≤ w n := fun n => stepW_nonneg hτT.le n
  have hsw : ∑ n ∈ Finset.range N, w n = T - τ := sum_stepW H.hh hτT.le
  have i1 : ∀ n, Integrable (fun ω => f (eulerChain b σ (h / 2) x₀ W (2 * n) ω)) P := fun n =>
    integrable_f_euler_omega (σ := σ) hW Hh hf x₀ (2 * n)
  have i2 : ∀ n, Integrable (fun ω => f (eulerChain b σ h x₀ W n ω)) P := fun n =>
    integrable_f_euler_omega (σ := σ) hW H hf x₀ n
  have hint : ∀ n ∈ Finset.range N, Integrable (fun ω => w n *
      (f (eulerChain b σ (h / 2) x₀ W (2 * n) ω) - f (eulerChain b σ h x₀ W n ω))) P :=
    fun n _ => ((i1 n).sub (i2 n)).const_mul _
  rw [integral_const_mul, integral_finsetSum _ hint]
  have e1 : ∀ n, ∫ ω, w n * (f (eulerChain b σ (h / 2) x₀ W (2 * n) ω) - f (eulerChain b σ h x₀ W n ω)) ∂P
      = w n * (meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n) := fun n => by
    rw [integral_const_mul, integral_sub (i1 n) (i2 n), meanH_eq_omega (σ := σ) hW Hh hf,
      meanH_eq_omega (σ := σ) hW H hf]
  simp_rw [e1]
  obtain ⟨-, b1⟩ := ellH_spec (σ := σ) Hh hσ hf x₀
  obtain ⟨-, b2⟩ := ellH_spec (σ := σ) H hσ hf x₀
  set Δ := ellH b σ (h / 2) f x₀ - ellH b σ h f x₀
  set M := Real.sqrt (3 * Upsilon1Sq b σ α x₀)
  have hΔ : Δ = (T - τ)⁻¹ * ∑ n ∈ Finset.range N, w n * Δ := by
    rw [← Finset.sum_mul, hsw]; field_simp
  rw [hΔ, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hTτ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hTτ).le
  have hapos : 0 < a := by have := H.hL2; have := H.hα; rw [ha]; linarith
  have hexp := sum_stepW_exp_le (h := h) (τ := τ) (T := T) H.hh hτT.le hapos
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n, |w n * (meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n) - w n * Δ|
      ≤ 2 * K * M * (w n * Real.exp (-(a * h) * n)) := fun n => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 n)]
    have e : meanH b σ (h / 2) f x₀ (2 * n) - meanH b σ h f x₀ n - Δ
        = (meanH b σ (h / 2) f x₀ (2 * n) - ellH b σ (h / 2) f x₀)
          - (meanH b σ h f x₀ n - ellH b σ h f x₀) := by ring
    rw [e]
    have t1 := b1 (2 * n)
    have t2 := b2 n
    have hle : Real.exp (-((α - h / 2 * L ^ 2 / 2) * (h / 2)) * ((2 * n : ℕ) : ℝ))
        ≤ Real.exp (-(a * h) * n) := by
      apply Real.exp_le_exp.2
      push_cast
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have := H.hh; have := H.L2pos
      have hp := mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg L)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      rw [ha]; nlinarith
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have t1' : |meanH b σ (h / 2) f x₀ (2 * n) - ellH b σ (h / 2) f x₀| ≤ K * Real.exp (-(a * h) * n) * M :=
      t1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle K.2) hM0)
    have t2' : |meanH b σ h f x₀ n - ellH b σ h f x₀| ≤ K * Real.exp (-(a * h) * n) * M := t2
    have := abs_sub _ _ |>.trans (add_le_add t1' t2')
    calc w n * |_| ≤ w n * (K * Real.exp (-(a * h) * n) * M + K * Real.exp (-(a * h) * n) * M) :=
          mul_le_mul_of_nonneg_left this (hw0 n)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

theorem level0_mean {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    |∫ ω, lev0Avg b σ f x₀ h τ T (incr W h ω) ∂P - ellH b σ h f x₀|
      ≤ (T - τ)⁻¹ * (K * Real.sqrt (3 * Upsilon1Sq b σ α x₀)
          * (Real.exp ((α - h * L ^ 2 / 2) * h) * Real.exp (-((α - h * L ^ 2 / 2) * τ))
            / (α - h * L ^ 2 / 2))) := by
  simp_rw [lev0Avg_incr (f := f) (b := b) (σ := σ) (W := W) x₀ τ T]
  set N := ⌊T / h⌋₊ + 1
  set a := α - h * L ^ 2 / 2 with ha
  set w := stepW h τ T
  have hTτ : 0 < T - τ := by linarith
  have hw0 : ∀ n, 0 ≤ w n := fun n => stepW_nonneg hτT.le n
  have hsw : ∑ n ∈ Finset.range N, w n = T - τ := sum_stepW H.hh hτT.le
  have i2 : ∀ n, Integrable (fun ω => f (eulerChain b σ h x₀ W n ω)) P := fun n =>
    integrable_f_euler_omega (σ := σ) hW H hf x₀ n
  have hint : ∀ n ∈ Finset.range N, Integrable (fun ω => w n * f (eulerChain b σ h x₀ W n ω)) P :=
    fun n _ => (i2 n).const_mul _
  rw [integral_const_mul, integral_finsetSum _ hint]
  have e1 : ∀ n, ∫ ω, w n * f (eulerChain b σ h x₀ W n ω) ∂P = w n * meanH b σ h f x₀ n := fun n => by
    rw [integral_const_mul, meanH_eq_omega (σ := σ) hW H hf]
  simp_rw [e1]
  obtain ⟨-, b2⟩ := ellH_spec (σ := σ) H hσ hf x₀
  set Δ := ellH b σ h f x₀
  set M := Real.sqrt (3 * Upsilon1Sq b σ α x₀)
  have hΔ : Δ = (T - τ)⁻¹ * ∑ n ∈ Finset.range N, w n * Δ := by
    rw [← Finset.sum_mul, hsw]; field_simp
  rw [hΔ, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hTτ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hTτ).le
  have hapos : 0 < a := by have := H.hL2; have := H.hα; rw [ha]; linarith
  have hexp := sum_stepW_exp_le (h := h) (τ := τ) (T := T) H.hh hτT.le hapos
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n, |w n * meanH b σ h f x₀ n - w n * Δ|
      ≤ K * M * (w n * Real.exp (-(a * h) * n)) := fun n => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 n)]
    have t2 := b2 n
    calc w n * |_| ≤ w n * (K * Real.exp (-(a * h) * n) * M) := mul_le_mul_of_nonneg_left t2 (hw0 n)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

end lev

end

section


theorem R_facts (U ε : ℝ) (hU : 1 ≤ U) (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ MLLangevin.General.Reps (Real.sqrt U) (1 / 2) ε ∧
    U / ε ^ 2 ≤ (2 : ℝ) ^ MLLangevin.General.Reps (Real.sqrt U) (1 / 2) ε ∧
    (2 : ℝ) ^ MLLangevin.General.Reps (Real.sqrt U) (1 / 2) ε < 2 * (U / ε ^ 2) := by
  unfold MLLangevin.General.Reps
  set y := Real.sqrt U / ε with hy
  have hsU : 1 ≤ Real.sqrt U := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hU
  have hy1 : 1 < y := by rw [hy, lt_div_iff₀ hε]; linarith
  set t := Real.logb 2 y / (1 / 2) with ht
  have ht0 : 0 < t := by
    rw [ht]; apply div_pos _ (by norm_num)
    exact Real.logb_pos (by norm_num) hy1
  have hy2 : y ^ 2 = U / ε ^ 2 := by
    rw [hy, div_pow, Real.sq_sqrt (by linarith)]
  have h2t : (2 : ℝ) ^ t = U / ε ^ 2 := by
    rw [ht, show Real.logb 2 y / (1 / 2) = Real.logb 2 y * 2 by ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), ← hy2]
    norm_cast
  have hc1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hc2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
  refine ⟨Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [h0] at hc1; simp at hc1; linarith), ?_, ?_⟩
  · rw [← h2t, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
  · rw [← h2t, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ (⌈t⌉₊ : ℝ) < 2 ^ (t + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc2
      _ = 2 * 2 ^ t := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

theorem tau_facts (U ε α : ℝ) (hU : 1 ≤ U) (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) :
    0 ≤ 2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log (Real.sqrt U) ∧
    Real.exp (α * (2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log (Real.sqrt U)))
      = Real.sqrt U / ε ^ 2 ∧
    α * (2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log (Real.sqrt U))
      = Real.log (Real.sqrt U * ε⁻¹ ^ 2) := by
  have hsU : 1 ≤ Real.sqrt U := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hU
  have hl : Real.log ε < 0 := Real.log_neg hε hε1
  have hls : 0 ≤ Real.log (Real.sqrt U) := Real.log_nonneg hsU
  rw [abs_of_neg hl]
  have e : α * (2 * α⁻¹ * -Real.log ε + α⁻¹ * Real.log (Real.sqrt U))
      = Real.log (Real.sqrt U * ε⁻¹ ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    field_simp; push_cast; ring
  refine ⟨add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hls), ?_, e⟩
  rw [e, Real.exp_log (by positivity)]
  field_simp

/-- Convexity of `exp`: `e^{y c} ≤ 1 + y (e^c − 1)` for `y ∈ [0, 1]`. -/
theorem exp_mul_le_convex (y c : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (y * c) ≤ 1 + y * (Real.exp c - 1) := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ c) (by linarith : 0 ≤ 1 - y) hy0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  linarith

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

/-- Grid increments of a path. -/
noncomputable def pathInc {d : ℕ} (p : ℝ≥0 → SDEState d) (η : ℝ) : ℕ → SDEState d :=
  fun k => p (((k + 1 : ℕ) : ℝ) * η).toNNReal - p (((k : ℕ) : ℝ) * η).toNNReal

theorem measurable_pathInc {d : ℕ} (η : ℝ) :
    Measurable (fun p : ℝ≥0 → SDEState d => pathInc p η) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The level functionals of the estimator, as functions of the driving path. -/
noncomputable def levPsi {d : ℕ} (b : SDEState d → SDEState d) (σ : ℝ) (f : SDEState d → ℝ)
    (x₀ : SDEState d) (γ₀ τ : ℝ) (T : ℕ → ℝ) : ℕ → (ℝ≥0 → SDEState d) → ℝ
  | 0 => fun p => lev0Avg b σ f x₀ γ₀ τ (T 0) (pathInc p γ₀)
  | k + 1 => fun p => levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1)) (pathInc p (γ₀ / 2 ^ k / 2))

theorem sum_Icc_one (g : ℕ → ℝ) (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, g r = ∑ k ∈ Finset.range R, g (k + 1) := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem estimator_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (b : SDEState d → SDEState d) (σ : ℝ)
    (x₀ : SDEState d) (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (R : ℕ) (τ : ℝ) (T : ℕ → ℝ)
    (hτT : ∀ r ≤ R, τ ≤ T r) (B : ℕ → ℝ≥0 → Ω → SDEState d) (f : SDEState d → ℝ) (ω : Ω) :
    estimator b σ x₀ γ₀ R τ T B f ω
      = ∑ r ∈ Finset.range (R + 1), levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω) := by
  unfold estimator
  rw [Finset.sum_range_succ', add_comm, sum_Icc_one]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkR : k + 1 ≤ R := Finset.mem_range.1 hk
    simp only [Nat.add_sub_cancel]
    have hk' : (0 : ℝ) < γ₀ / 2 ^ k := by positivity
    have e2 : γ₀ / 2 ^ (k + 1) = γ₀ / 2 ^ k / 2 := by rw [pow_succ, div_div]
    rw [e2]
    rw [step_integral (fun n => f (eulerChain b σ (γ₀ / 2 ^ k / 2) x₀ (B (k + 1)) (2 * n) ω)
      - f (eulerChain b σ (γ₀ / 2 ^ k) x₀ (B (k + 1)) n ω)) hk' (hτT _ hkR)]
    show _ = levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1)) (incr (B (k + 1)) (γ₀ / 2 ^ k / 2) ω)
    rw [levAvg_incr]
  · rw [step_integral (fun n => f (eulerChain b σ γ₀ x₀ (B 0) n ω)) hγ₀ (hτT 0 (Nat.zero_le _))]
    show _ = lev0Avg b σ f x₀ γ₀ τ (T 0) (incr (B 0) γ₀ ω)
    rw [lev0Avg_incr]

end

section


theorem exp_half_le_two' : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
  nlinarith [Real.exp_pos (1 / 2)]

theorem sqrt3U_le (U : ℝ) (hU : 0 ≤ U) : Real.sqrt (3 * U) ≤ 2 * Real.sqrt U := by
  rw [Real.sqrt_mul (by norm_num)]
  have : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

theorem inv_sub_le (T τ : ℝ) (hτ : 0 ≤ τ) (h2 : 2 * τ < T) : (T - τ)⁻¹ ≤ 2 / T := by
  have hT : 0 < T := by linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ hT]; linarith

/-- Transient term of level `k+1` (with `p = 2^{k+1}`). -/
theorem trans_arith (K U α G Λ R ε τ a h p T : ℝ) (hK : 0 ≤ K) (hU : 1 ≤ U) (hα : 0 < α)
    (hG : 0 < G) (hΛ : 0.69 < Λ) (hR : 1 ≤ R) (hε : 0 < ε) (hp1 : 1 ≤ p) (hT : T = G / p)
    (h2 : 2 * τ < T) (hτ : 0 ≤ τ) (hαG : α * G = U * Λ * R ^ 2 / ε ^ 2)
    (hexpτ : Real.exp (α * τ) = Real.sqrt U / ε ^ 2) (hpε : p * ε ^ 2 ≤ U)
    (ha : 3 * α / 4 ≤ a) (ha2 : α - α / (2 * p) ≤ a) (hah : a * h ≤ 1 / 2) :
    (T - τ)⁻¹ * (2 * K * Real.sqrt (3 * U) * (Real.exp (a * h) * Real.exp (-(a * τ)) / a))
      ≤ 62 * K * ε ^ 2 / R ^ 2 := by
  have hp : 0 < p := by linarith
  have hU0 : 0 < U := by linarith
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.2 hU0
  have hsUU : Real.sqrt U ≤ U := by
    have := Real.sqrt_le_sqrt hU
    rw [Real.sqrt_one] at this
    nlinarith [Real.sq_sqrt hU0.le]
  have ha0 : 0 < a := by linarith
  have E1 : Real.exp (a * h) ≤ 2 := (Real.exp_le_exp.2 hah).trans exp_half_le_two'
  have E2 : Real.exp (-(a * τ)) ≤ ε ^ 2 / Real.sqrt U + 1 / p := by
    have hle : -(a * τ) ≤ -(α * τ) + 1 / p * (α * τ / 2) := by
      have : (α - α / (2 * p)) * τ ≤ a * τ := mul_le_mul_of_nonneg_right ha2 hτ
      have e : α / (2 * p) * τ = 1 / p * (α * τ / 2) := by field_simp
      nlinarith
    have hc := exp_mul_le_convex (1 / p) (α * τ / 2) (by positivity)
      (by rw [div_le_one hp]; exact hp1)
    have hc2 : Real.exp (α * τ / 2) ≤ Real.exp (α * τ) := Real.exp_le_exp.2 (by nlinarith)
    have hm : Real.exp (-(α * τ)) * Real.exp (α * τ) = 1 := by
      rw [← Real.exp_add]; simp
    have hneg : Real.exp (-(α * τ)) = ε ^ 2 / Real.sqrt U := by
      have : Real.exp (-(α * τ)) = (Real.exp (α * τ))⁻¹ := by rw [Real.exp_neg]
      rw [this, hexpτ, inv_div]
    calc Real.exp (-(a * τ)) ≤ Real.exp (-(α * τ) + 1 / p * (α * τ / 2)) := Real.exp_le_exp.2 hle
      _ = Real.exp (-(α * τ)) * Real.exp (1 / p * (α * τ / 2)) := Real.exp_add _ _
      _ ≤ Real.exp (-(α * τ)) * (1 + 1 / p * Real.exp (α * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have : 1 / p * (Real.exp (α * τ / 2) - 1) ≤ 1 / p * Real.exp (α * τ) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = Real.exp (-(α * τ)) + 1 / p := by
          rw [mul_add, mul_one, ← mul_assoc, mul_comm (Real.exp (-(α * τ))) (1 / p), mul_assoc, hm,
            mul_one]
      _ = ε ^ 2 / Real.sqrt U + 1 / p := by rw [hneg]
  have hTi := inv_sub_le T τ hτ h2
  have hT0 : 0 < T := by linarith
  have hS := sqrt3U_le U hU0.le
  have hQ : Real.exp (a * h) * Real.exp (-(a * τ)) / a
      ≤ 2 * (ε ^ 2 / Real.sqrt U + 1 / p) / (3 * α / 4) := by
    have h0 : 0 ≤ Real.exp (a * h) * Real.exp (-(a * τ)) := by positivity
    calc Real.exp (a * h) * Real.exp (-(a * τ)) / a
        ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / (3 * α / 4) :=
          div_le_div_of_nonneg_left h0 (by positivity) ha
      _ ≤ 2 * (ε ^ 2 / Real.sqrt U + 1 / p) / (3 * α / 4) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul E1 E2 (Real.exp_pos _).le (by norm_num)
  have hQ0 : 0 ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / a := by positivity
  calc (T - τ)⁻¹ * (2 * K * Real.sqrt (3 * U) * (Real.exp (a * h) * Real.exp (-(a * τ)) / a))
      ≤ (2 / T) * (2 * K * (2 * Real.sqrt U) * (2 * (ε ^ 2 / Real.sqrt U + 1 / p) / (3 * α / 4))) := by
        refine mul_le_mul hTi ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hQ hQ0 (by positivity)
    _ = 64 / 3 * K * (p * ε ^ 2 + Real.sqrt U) / (α * G) := by
        rw [hT]; field_simp; ring
    _ ≤ 64 / 3 * K * (2 * U) / (α * G) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 128 / 3 * K * ε ^ 2 / (Λ * R ^ 2) := by
        rw [hαG]; field_simp; ring
    _ ≤ 62 * K * ε ^ 2 / R ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        have : 0 ≤ K * ε ^ 2 * R ^ 2 := by positivity
        nlinarith

/-- Transient term of level `0`. -/
theorem trans0_arith (K U α G Λ R ε τ a h : ℝ) (hK : 0 ≤ K) (hU : 1 ≤ U) (hα : 0 < α)
    (hG : 0 < G) (hΛ : 0.69 < Λ) (hR : 1 ≤ R) (hε : 0 < ε)
    (h2 : 2 * τ < G) (hτ : 0 ≤ τ) (hαG : α * G = U * Λ * R ^ 2 / ε ^ 2)
    (ha : 3 * α / 4 ≤ a) (hah : a * h ≤ 1 / 2) :
    (G - τ)⁻¹ * (K * Real.sqrt (3 * U) * (Real.exp (a * h) * Real.exp (-(a * τ)) / a))
      ≤ 16 * K * ε ^ 2 / R ^ 2 := by
  have hU0 : 0 < U := by linarith
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.2 hU0
  have hsUU : Real.sqrt U ≤ U := by
    have := Real.sqrt_le_sqrt hU
    rw [Real.sqrt_one] at this
    nlinarith [Real.sq_sqrt hU0.le]
  have ha0 : 0 < a := by linarith
  have E1 : Real.exp (a * h) ≤ 2 := (Real.exp_le_exp.2 hah).trans exp_half_le_two'
  have E2 : Real.exp (-(a * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hTi := inv_sub_le G τ hτ h2
  have hS := sqrt3U_le U hU0.le
  have hQ : Real.exp (a * h) * Real.exp (-(a * τ)) / a ≤ 2 * 1 / (3 * α / 4) := by
    have h0 : 0 ≤ Real.exp (a * h) * Real.exp (-(a * τ)) := by positivity
    calc Real.exp (a * h) * Real.exp (-(a * τ)) / a
        ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / (3 * α / 4) :=
          div_le_div_of_nonneg_left h0 (by positivity) ha
      _ ≤ 2 * 1 / (3 * α / 4) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul E1 E2 (Real.exp_pos _).le (by norm_num)
  have hQ0 : 0 ≤ Real.exp (a * h) * Real.exp (-(a * τ)) / a := by positivity
  calc (G - τ)⁻¹ * (K * Real.sqrt (3 * U) * (Real.exp (a * h) * Real.exp (-(a * τ)) / a))
      ≤ (2 / G) * (K * (2 * Real.sqrt U) * (2 * 1 / (3 * α / 4))) := by
        refine mul_le_mul hTi ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hQ hQ0 (by positivity)
    _ = 32 / 3 * K * Real.sqrt U / (α * G) := by field_simp; ring
    _ ≤ 32 / 3 * K * U / (α * G) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hsUU (by positivity)
    _ = 32 / 3 * K * ε ^ 2 / (Λ * R ^ 2) := by
        rw [hαG]; field_simp
    _ ≤ 16 * K * ε ^ 2 / R ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        have : 0 ≤ K * ε ^ 2 * R ^ 2 := by positivity
        nlinarith

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open EthierKurtz
open MLLangevin.ConvexA2

theorem LHyp_level {d : ℕ} {b : SDEState d → SDEState d} {L α : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (hα1 : α ≤ 1) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2)) (k : ℕ) :
    LHyp b L α (γ₀ / 2 ^ k) where
  lip := hLip
  conv := hC
  hα := hα
  hαL := hαL
  hα1 := hα1
  hh := by positivity
  hhα := le_trans (div_le_self hγ₀.le (one_le_pow₀ (by norm_num))) (le_trans hγ₀' (min_le_left _ _))
  hh1 := le_trans (div_le_self hγ₀.le (one_le_pow₀ (by norm_num))) (le_trans hγ₀' (min_le_right _ _))

theorem eLpNorm_two_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (h : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal M) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num), Real.sqrt_eq_rpow]

theorem lintegral_enorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1; funext x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
  nlinarith [Real.exp_pos (1 / 2)]



theorem div_alphaT_le (X α T τ : ℝ) (hX : 0 ≤ X) (hα : 0 < α) (hτ : 0 ≤ τ) (h2 : 2 * τ < T) :
    X / (α * (T - τ)) ≤ 2 * X / (α * T) := by
  have hT : 0 < T := by linarith
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_nonneg hX hα.le]

theorem var_arith0 (K U α G Λ R ε X : ℝ) (hK : 0 ≤ K) (hU : 0 < U) (hα : 0 < α) (hG : 0 < G)
    (hΛ : 0.69 < Λ) (hR : 1 ≤ R) (hε : 0 < ε) (hαG : α * G = U * Λ * R ^ 2 / ε ^ 2)
    (hX : X ≤ 2 * (12 * K ^ 2 * U) / (α * G)) :
    X ≤ 80 * K ^ 2 * ε ^ 2 * (0 + 5) / R ^ 2 := by
  rw [hαG] at hX
  have e : 2 * (12 * K ^ 2 * U) / (U * Λ * R ^ 2 / ε ^ 2) = 24 * K ^ 2 * ε ^ 2 / (Λ * R ^ 2) := by
    field_simp; ring
  rw [e] at hX
  refine hX.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ K ^ 2 * ε ^ 2 * R ^ 2 := by positivity
  nlinarith

theorem var_arith1 (K U α G Λ R ε X p c2 lg r : ℝ) (hK : 0 ≤ K) (hU : 0 < U) (hα : 0 < α)
    (hG : 0 < G) (hΛ : 0.69 < Λ) (hR : 1 ≤ R) (hε : 0 < ε) (hp : 0 < p)
    (hαG : α * G = U * Λ * R ^ 2 / ε ^ 2) (hc2 : c2 = 1 / p) (hlg : lg ≤ 4 + r)
    (hX : X ≤ 2 * (27 * K ^ 2 * U * c2 * lg) / (α * (G / p))) (hlg0 : 0 ≤ lg) :
    X ≤ 80 * K ^ 2 * ε ^ 2 * (r + 5) / R ^ 2 := by
  have e1 : α * (G / p) = U * Λ * R ^ 2 / ε ^ 2 / p := by rw [← hαG]; ring
  rw [e1, hc2] at hX
  have e : 2 * (27 * K ^ 2 * U * (1 / p) * lg) / (U * Λ * R ^ 2 / ε ^ 2 / p)
      = 54 * K ^ 2 * ε ^ 2 * lg / (Λ * R ^ 2) := by
    field_simp; ring
  rw [e] at hX
  refine hX.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ K ^ 2 * ε ^ 2 * R ^ 2 := by positivity
  have h2 : lg ≤ r + 5 := by linarith
  have h3 : 0 ≤ r + 5 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg h1 h3, mul_nonneg h1 hlg0]

section lvl
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {b : SDEState d → SDEState d} {L α σ : ℝ}
  {f : SDEState d → ℝ} {K : ℝ≥0}

theorem lvl0_var {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) {τ T : ℝ} (hτ : 0 ≤ τ) (h2 : 2 * τ < T) :
    variance (fun ω => lev0Avg b σ f x₀ h τ T (incr W h ω)) P
      ≤ 2 * (12 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀) / (α * T) := by
  rw [(memLp_var_incr hW H.hh (lev0Avg b σ f x₀ h τ T)
    (measurable_lev0Avg H hf x₀ τ T) (memLp_lev0Avg H hf x₀ τ T)).2]
  refine (var_lev0Avg H hσ hf x₀ hτ (by linarith)).trans ?_
  have := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  exact div_alphaT_le _ α T τ (by positivity) H.hα hτ h2

theorem lvlk_var {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) {h : ℝ} (H : LHyp b L α h) (hσ : 0 < σ) (hf : LipschitzWith K f)
    (x₀ : SDEState d) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : h * (L ^ 2 / α) ≤ c ^ 2)
    {τ T : ℝ} (hτ : 0 ≤ τ) (h2 : 2 * τ < T) :
    variance (fun ω => levAvg b σ f x₀ h τ T (incr W (h / 2) ω)) P
      ≤ 2 * (27 * (K : ℝ) ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2 * (4 + 2 * Real.log (1 / c)))
        / (α * T) := by
  rw [(memLp_var_incr hW (by have := H.hh; positivity) (levAvg b σ f x₀ h τ T)
    (measurable_levAvg H hσ hf x₀ τ T) (memLp_levAvg H hσ hf x₀ τ T)).2]
  refine (var_levAvg H hσ hf x₀ c hc0 hc1 hc hτ (by linarith)).trans ?_
  have : 0 ≤ 4 + 2 * Real.log (1 / c) := by
    have : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
    linarith
  have := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  exact div_alphaT_le _ α T τ (by positivity) H.hα hτ h2

end lvl

theorem var_part {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → ℝ≥0 → Ω → SDEState d) (hB : ∀ r, IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hσ : 0 < σ)
    (f : SDEState d → ℝ) (Kn : ℝ≥0) (hfK : LipschitzWith Kn f)
    (x₀ : SDEState d) (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2))
    (hε : 0 < ε) (R : ℕ) (hRr : (1 : ℝ) ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ) (T : ℕ → ℝ) (G Λ : ℝ)
    (hG0 : 0 < G) (hΛ : 0.69 < Λ) (hT : ∀ r : ℕ, T r = G / 2 ^ r)
    (hαG : α * G = Upsilon1Sq b σ α x₀ * Λ * (R : ℝ) ^ 2 / ε ^ 2)
    (hT2 : ∀ r, r < R → 2 * τ < T r) :
    MemLp (fun ω => ∑ r ∈ Finset.range R, levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω)) 2 P ∧
    variance (fun ω => ∑ r ∈ Finset.range R, levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω)) P
      ≤ 480 * (Kn : ℝ) ^ 2 * ε ^ 2 := by
  set K : ℝ := (Kn : ℝ) with hKn
  have hK0 : 0 ≤ K := Kn.2
  have hU1 : 1 ≤ Upsilon1Sq b σ α x₀ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hU0 : 0 < Upsilon1Sq b σ α x₀ := by linarith
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2 := by
    have hγ₀a : γ₀ ≤ α / (2 * L ^ 2) := le_trans hγ₀' (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hγ₀a
    rw [mul_div_assoc', div_le_iff₀ hα]; linarith
  have HL : ∀ k : ℕ, LHyp b L α (γ₀ / 2 ^ k) := LHyp_level hLip hC hα hαL hα1 hγ₀ hγ₀'
  have H0 : LHyp b L α γ₀ := by simpa using HL 0
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Ω → ℝ,
      A = fun r ω => levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω) := ⟨_, rfl⟩
  have hpath : ∀ r, Measurable (fun ω => fun t => B r t ω) := fun r =>
    measurable_pi_lambda _ fun t => (hB r).1 t
  have hPsi : ∀ r, Measurable (levPsi b σ f x₀ γ₀ τ T r) := by
    intro r
    cases r with
    | zero => exact (measurable_lev0Avg (σ := σ) H0 hfK x₀ τ (T 0)).comp (measurable_pathInc γ₀)
    | succ k => exact (measurable_levAvg (HL k) hσ hfK x₀ τ (T (k + 1))).comp (measurable_pathInc _)
  have hmem : ∀ r, MemLp (A r) 2 P := by
    intro r
    rw [hA]
    cases r with
    | zero =>
      exact (memLp_var_incr (hB 0) hγ₀ (lev0Avg b σ f x₀ γ₀ τ (T 0))
        (measurable_lev0Avg H0 hfK x₀ τ (T 0)) (memLp_lev0Avg H0 hfK x₀ τ (T 0))).1
    | succ k =>
      exact (memLp_var_incr (hB (k + 1)) (by have := (HL k).hh; positivity)
        (levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1)))
        (measurable_levAvg (HL k) hσ hfK x₀ τ (T (k + 1)))
        (memLp_levAvg (HL k) hσ hfK x₀ τ (T (k + 1)))).1
  have hvar0 : variance (A 0) P ≤ 80 * K ^ 2 * ε ^ 2 * (((0 : ℕ) : ℝ) + 5) / (R : ℝ) ^ 2 := by
    have h2 := hT2 0 (by exact_mod_cast (show (0:ℝ) < R by linarith))
    have h3 := lvl0_var (hB 0) H0 hσ hfK x₀ hτ0 h2
    have heq : 2 * (12 * K ^ 2 * Upsilon1Sq b σ α x₀) / (α * T 0)
        = 2 * (12 * K ^ 2 * Upsilon1Sq b σ α x₀) / (α * G) := by
      rw [hT 0, pow_zero, div_one]
    have h3' := h3.trans (le_of_eq heq)
    have e : variance (A 0) P = variance (fun ω => lev0Avg b σ f x₀ γ₀ τ (T 0) (incr (B 0) γ₀ ω)) P := by
      rw [hA]; rfl
    rw [e]; push_cast
    exact var_arith0 K _ α G Λ R ε _ hK0 hU0 hα hG0 hΛ hRr hε hαG h3'
  have hvark : ∀ k, k + 1 < R →
      variance (A (k + 1)) P ≤ 80 * K ^ 2 * ε ^ 2 * (((k + 1 : ℕ) : ℝ) + 5) / (R : ℝ) ^ 2 := by
    intro k hk
    have h2 := hT2 (k + 1) hk
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ (k + 1) := ⟨_, rfl⟩
    have hp0 : 0 < p := by rw [hp]; positivity
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (1 / p) := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.2 (by positivity)
    have hc1 : c ≤ 1 := by
      rw [hc, Real.sqrt_le_one]
      rw [div_le_one hp0, hp]; exact one_le_pow₀ (by norm_num)
    have hcc : c ^ 2 = 1 / p := by rw [hc]; exact Real.sq_sqrt (by positivity)
    have hch : γ₀ / 2 ^ k * (L ^ 2 / α) ≤ c ^ 2 := by
      rw [hcc]
      have h2k : (0:ℝ) < 2 ^ k := by positivity
      calc γ₀ / 2 ^ k * (L ^ 2 / α) = γ₀ * (L ^ 2 / α) / 2 ^ k := by ring
        _ ≤ (1 / 2) / 2 ^ k := div_le_div_of_nonneg_right hγl h2k.le
        _ = 1 / p := by rw [hp, pow_succ]; field_simp
    have h3 := lvlk_var (hB (k + 1)) (HL k) hσ hfK x₀ c hc0 hc1 hch hτ0 h2
    have heq : 2 * (27 * K ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2 * (4 + 2 * Real.log (1 / c))) / (α * T (k + 1))
        = 2 * (27 * K ^ 2 * Upsilon1Sq b σ α x₀ * c ^ 2 * (4 + 2 * Real.log (1 / c))) / (α * (G / p)) := by
      rw [hT (k + 1), hp]
    have h3' := h3.trans (le_of_eq heq)
    have hlg0 : 0 ≤ 4 + 2 * Real.log (1 / c) := by
      have : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
      linarith
    have hlg : 4 + 2 * Real.log (1 / c) ≤ 4 + ((k + 1 : ℕ) : ℝ) := by
      have e : 2 * Real.log (1 / c) = Real.log p := by
        rw [hc, one_div, Real.log_inv, Real.log_sqrt (by positivity), Real.log_div (by norm_num)
          (by positivity), Real.log_one]
        ring
      rw [e, hp, Real.log_pow]
      have := Real.log_two_lt_d9
      have : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith
    have e : variance (A (k + 1)) P = variance (fun ω => levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1))
        (incr (B (k + 1)) (γ₀ / 2 ^ k / 2) ω)) P := by
      rw [hA]; rfl
    rw [e]
    exact var_arith1 K _ α G Λ R ε _ p (c ^ 2) _ _ hK0 hU0 hα hG0 hΛ hRr hε hp0 hαG hcc
      hlg h3' hlg0
  have hvar : ∀ r, r < R → variance (A r) P ≤ 80 * K ^ 2 * ε ^ 2 * ((r : ℝ) + 5) / (R : ℝ) ^ 2 := by
    intro r hr
    cases r with
    | zero => exact_mod_cast hvar0
    | succ k => exact hvark k hr
  -- independence
  have hind' : iIndepFun A P := by
    rw [hA]; exact hind.comp (fun r => levPsi b σ f x₀ γ₀ τ T r) hPsi
  have hsum : variance (∑ r ∈ Finset.range R, A r) P = ∑ r ∈ Finset.range R, variance (A r) P :=
    IndepFun.variance_sum (fun r _ => hmem r) (fun i _ j _ hij => hind'.indepFun hij)
  have efun : (fun ω => ∑ r ∈ Finset.range R, levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω))
      = ∑ r ∈ Finset.range R, A r := by
    funext ω; rw [Finset.sum_apply, hA]
  rw [efun]
  refine ⟨memLp_finsetSum' _ fun r _ => hmem r, ?_⟩
  rw [hsum]
  calc ∑ r ∈ Finset.range R, variance (A r) P
      ≤ ∑ r ∈ Finset.range R, 80 * K ^ 2 * ε ^ 2 * ((r : ℝ) + 5) / (R : ℝ) ^ 2 :=
        Finset.sum_le_sum fun r hr => hvar r (Finset.mem_range.1 hr)
    _ ≤ ∑ r ∈ Finset.range R, 80 * K ^ 2 * ε ^ 2 * (6 * (R : ℝ)) / (R : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : (r : ℝ) + 5 ≤ 6 * R := by
          have : (r : ℝ) < R := by exact_mod_cast Finset.mem_range.1 hr
          linarith
        have : 0 ≤ 80 * K ^ 2 * ε ^ 2 := by positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr' this) (by positivity)
    _ = 480 * K ^ 2 * ε ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring


theorem ah_le_half (α h γ₀ L : ℝ) (hα1 : α ≤ 1) (hh : 0 < h) (hhγ : h ≤ γ₀)
    (hγ : γ₀ ≤ 1 / 2) : (α - h * L ^ 2 / 2) * h ≤ 1 / 2 := by
  have h1 : (α - h * L ^ 2 / 2) * h = α * h - h ^ 2 * L ^ 2 / 2 := by ring
  have h2 : 0 ≤ h ^ 2 * L ^ 2 / 2 := by positivity
  have h3 : α * h ≤ 1 * (1 / 2) := mul_le_mul hα1 (hhγ.trans hγ) hh.le zero_le_one
  linarith

theorem bias_final (K ε x y z Rp : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε < 1) (hRp : 0 ≤ Rp)
    (hx : x ≤ Rp * (62 * K * ε ^ 2 / (Rp + 1) ^ 2)) (hy : y ≤ 16 * K * ε ^ 2 / (Rp + 1) ^ 2)
    (hz : z ≤ 5 * K * ε) : x + y + z ≤ 100 * K * ε := by
  have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
  have hR1 : (1 : ℝ) ≤ (Rp + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hRR : Rp ≤ (Rp + 1) ^ 2 := by nlinarith
  have hKe : 0 ≤ K * ε ^ 2 := by positivity
  have t1 : Rp * (62 * K * ε ^ 2 / (Rp + 1) ^ 2) ≤ 62 * K * ε ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have t2 : 16 * K * ε ^ 2 / (Rp + 1) ^ 2 ≤ 16 * K * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t3 : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hε2 hK
  linarith

theorem ell_arith (K c2 h ε : ℝ) (hK : 0 ≤ K) (hc2 : 0 ≤ c2) (hh : 0 ≤ h) (hε : 0 < ε)
    (hch : c2 * h ≤ 3 / 2 * ε ^ 2) :
    K * (4 * Real.sqrt c2 * Real.sqrt h) ≤ 5 * K * ε := by
  have e : 4 * Real.sqrt c2 * Real.sqrt h = 4 * Real.sqrt (c2 * h) := by
    rw [Real.sqrt_mul hc2]; ring
  rw [e]
  have h1 : Real.sqrt (c2 * h) ≤ 5 / 4 * ε := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  nlinarith

theorem bias_part {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → ℝ≥0 → Ω → SDEState d) (hB : ∀ r, IsStandardBrownian P (B r))
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hσ : 0 < σ)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d)
    (hX : ∀ x, IsAddSolution b σ (B 0) x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    (f : SDEState d → ℝ) (Kn : ℝ≥0) (hfK : LipschitzWith Kn f) (hfπ : Integrable f π)
    (x₀ : SDEState d) (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2))
    (hε : 0 < ε) (hε1 : ε < 1) (R : ℕ) (hR1 : 1 ≤ R)
    (hR2 : Upsilon1Sq b σ α x₀ / ε ^ 2 ≤ (2 : ℝ) ^ R)
    (hR3 : (2 : ℝ) ^ R < 2 * (Upsilon1Sq b σ α x₀ / ε ^ 2))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτexp : Real.exp (α * τ) = Real.sqrt (Upsilon1Sq b σ α x₀) / ε ^ 2)
    (T : ℕ → ℝ) (G Λ : ℝ)
    (hG0 : 0 < G) (hΛ : 0.69 < Λ) (hT : ∀ r : ℕ, T r = G / 2 ^ r)
    (hαG : α * G = Upsilon1Sq b σ α x₀ * Λ * (R : ℝ) ^ 2 / ε ^ 2)
    (hT2 : ∀ r, r < R → 2 * τ < T r) :
    |∫ ω, (∑ r ∈ Finset.range R, levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω)) ∂P - ∫ x, f x ∂π|
      ≤ 100 * (Kn : ℝ) * ε := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  set K : ℝ := (Kn : ℝ) with hKn
  have hK0 : 0 ≤ K := Kn.2
  set U := Upsilon1Sq b σ α x₀ with hUdef
  have hU1 : 1 ≤ U := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hU0 : 0 < U := by linarith
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hγ₀h : γ₀ ≤ 1 / 2 := le_trans hγ₀' (min_le_right _ _)
  have hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2 := by
    have hγ₀a : γ₀ ≤ α / (2 * L ^ 2) := le_trans hγ₀' (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hγ₀a
    rw [mul_div_assoc', div_le_iff₀ hα]; linarith
  have hγL : γ₀ * L ^ 2 ≤ α / 2 := by
    have : γ₀ * L ^ 2 = γ₀ * (L ^ 2 / α) * α := by field_simp
    rw [this]; nlinarith
  have hRr : (1 : ℝ) ≤ ((R' + 1 : ℕ) : ℝ) := by exact_mod_cast hR1
  have HL : ∀ k : ℕ, LHyp b L α (γ₀ / 2 ^ k) := LHyp_level hLip hC hα hαL hα1 hγ₀ hγ₀'
  have H0 : LHyp b L α γ₀ := by simpa using HL 0
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Ω → ℝ,
      A = fun r ω => levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω) := ⟨_, rfl⟩
  have hint : ∀ r, Integrable (A r) P := by
    intro r
    rw [hA]
    cases r with
    | zero =>
      exact (memLp_var_incr (hB 0) hγ₀ (lev0Avg b σ f x₀ γ₀ τ (T 0))
        (measurable_lev0Avg H0 hfK x₀ τ (T 0)) (memLp_lev0Avg H0 hfK x₀ τ (T 0))).1.integrable
        one_le_two
    | succ k =>
      exact (memLp_var_incr (hB (k + 1)) (by have := (HL k).hh; positivity)
        (levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1)))
        (measurable_levAvg (HL k) hσ hfK x₀ τ (T (k + 1)))
        (memLp_levAvg (HL k) hσ hfK x₀ τ (T (k + 1)))).1.integrable one_le_two
  have efun : (fun ω => ∑ r ∈ Finset.range (R' + 1), levPsi b σ f x₀ γ₀ τ T r (fun t => B r t ω))
      = fun ω => ∑ r ∈ Finset.range (R' + 1), A r ω := by
    funext ω; rw [hA]
  rw [efun, integral_finsetSum _ fun r _ => hint r, Finset.sum_range_succ']
  -- level 0
  have hτT0 : 2 * τ < T 0 := hT2 0 (by omega)
  have hT0 : T 0 = G := by rw [hT 0, pow_zero, div_one]
  have e0 : |∫ ω, A 0 ω ∂P - ellH b σ γ₀ f x₀| ≤ 16 * K * ε ^ 2 / ((R' + 1 : ℕ) : ℝ) ^ 2 := by
    have hm := level0_mean (hB 0) H0 hσ hfK x₀ hτ0 (by linarith : τ < T 0)
    have e : ∫ ω, A 0 ω ∂P = ∫ ω, lev0Avg b σ f x₀ γ₀ τ (T 0) (incr (B 0) γ₀ ω) ∂P := by
      rw [hA]; rfl
    rw [e]
    refine hm.trans ?_
    rw [hT0]
    rw [hT0] at hτT0
    exact trans0_arith K U α G Λ _ ε τ _ γ₀ hK0 hU1 hα hG0 hΛ hRr hε hτT0 hτ0 hαG
      (by nlinarith) (ah_le_half α γ₀ γ₀ L hα1 hγ₀ le_rfl hγ₀h)
  -- levels k+1
  have ek : ∀ k ∈ Finset.range R', |∫ ω, A (k + 1) ω ∂P
      - (ellH b σ (γ₀ / 2 ^ (k + 1)) f x₀ - ellH b σ (γ₀ / 2 ^ k) f x₀)|
        ≤ 62 * K * ε ^ 2 / ((R' + 1 : ℕ) : ℝ) ^ 2 := by
    intro k hk
    have hkR : k < R' := Finset.mem_range.1 hk
    have h2 := hT2 (k + 1) (by omega)
    have hm := level_mean (hB (k + 1)) (HL k) hσ hfK x₀ hτ0 (by linarith : τ < T (k + 1))
    have e : ∫ ω, A (k + 1) ω ∂P = ∫ ω, levAvg b σ f x₀ (γ₀ / 2 ^ k) τ (T (k + 1))
        (incr (B (k + 1)) (γ₀ / 2 ^ k / 2) ω) ∂P := by
      rw [hA]; rfl
    have e2 : γ₀ / 2 ^ (k + 1) = γ₀ / 2 ^ k / 2 := by rw [pow_succ, div_div]
    rw [e, e2]
    refine hm.trans ?_
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hp1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hhk : γ₀ / 2 ^ k * L ^ 2 / 2 ≤ α / (2 * 2 ^ (k + 1)) := by
      rw [pow_succ (2:ℝ) k]
      have : γ₀ / 2 ^ k * L ^ 2 / 2 = γ₀ * L ^ 2 / (2 * 2 ^ k) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhk2 : γ₀ / 2 ^ k ≤ γ₀ := div_le_self hγ₀.le (one_le_pow₀ (by norm_num))
    have hpε : (2 : ℝ) ^ (k + 1) * ε ^ 2 ≤ U := by
      have h1 : (2 : ℝ) ^ (k + 1) * 2 ≤ 2 ^ (R' + 1) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℝ) ^ (k + 1) < U / ε ^ 2 := by linarith
      rw [lt_div_iff₀ (by positivity)] at h3; linarith
    exact trans_arith K U α G Λ _ ε τ _ (γ₀ / 2 ^ k) (2 ^ (k + 1)) (T (k + 1)) hK0 hU1 hα hG0 hΛ hRr
      hε hp1 (hT (k + 1)) h2 hτ0 hαG hτexp hpε
      (by have : γ₀ / 2 ^ k * L ^ 2 / 2 ≤ γ₀ * L ^ 2 / 2 := by
            have := mul_le_mul_of_nonneg_right hhk2 hL2.le; linarith
          linarith)
      (by linarith)
      (ah_le_half α (γ₀ / 2 ^ k) γ₀ L hα1 (by positivity) hhk2 hγ₀h)
  -- telescoping
  have htel : ∑ k ∈ Finset.range R', (ellH b σ (γ₀ / 2 ^ (k + 1)) f x₀ - ellH b σ (γ₀ / 2 ^ k) f x₀)
      = ellH b σ (γ₀ / 2 ^ R') f x₀ - ellH b σ γ₀ f x₀ := by
    rw [Finset.sum_range_sub (fun k => ellH b σ (γ₀ / 2 ^ k) f x₀) R']
    simp
  -- ℓ against π
  have hell : |ellH b σ (γ₀ / 2 ^ R') f x₀ - ∫ x, f x ∂π| ≤ 5 * K * ε := by
    refine (ellH_sub_pi (hB 0) (HL R') hσ x₀ hX hπ hfK hfπ).trans ?_
    apply ell_arith K _ _ ε hK0 (by positivity) (by positivity) hε
    have hUb : α⁻¹ ^ 2 * ‖b x₀‖ ^ 2 + α⁻¹ * σ ^ 2 * d ≤ U := le_max_right _ _
    have e : 3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ)) * (γ₀ / 2 ^ R')
        = 3 / 2 * (γ₀ * (L ^ 2 / α) / 2 ^ R') * (α⁻¹ ^ 2 * ‖b x₀‖ ^ 2 + α⁻¹ * σ ^ 2 * d) := by
      field_simp
    rw [e]
    have h2R : (0 : ℝ) < 2 ^ R' := by positivity
    have h1 : γ₀ * (L ^ 2 / α) / 2 ^ R' ≤ ε ^ 2 / U := by
      rw [div_le_div_iff₀ h2R hU0]
      have : U ≤ ε ^ 2 * 2 ^ (R' + 1) := by
        rw [div_le_iff₀ (by positivity)] at hR2; linarith
      rw [pow_succ (2:ℝ) R'] at this
      have h5 := mul_le_mul_of_nonneg_right hγl hU0.le
      linarith
    have h3 : 0 ≤ α⁻¹ ^ 2 * ‖b x₀‖ ^ 2 + α⁻¹ * σ ^ 2 * d := by positivity
    have h4 : 0 ≤ γ₀ * (L ^ 2 / α) / 2 ^ R' := by positivity
    calc 3 / 2 * (γ₀ * (L ^ 2 / α) / 2 ^ R') * (α⁻¹ ^ 2 * ‖b x₀‖ ^ 2 + α⁻¹ * σ ^ 2 * d)
        ≤ 3 / 2 * (ε ^ 2 / U) * U := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hUb h3 (by positivity)
      _ = 3 / 2 * ε ^ 2 := by field_simp
  -- assemble
  have hsplit : ∑ k ∈ Finset.range R', ∫ ω, A (k + 1) ω ∂P + ∫ ω, A 0 ω ∂P - ∫ x, f x ∂π
      = ∑ k ∈ Finset.range R', (∫ ω, A (k + 1) ω ∂P
          - (ellH b σ (γ₀ / 2 ^ (k + 1)) f x₀ - ellH b σ (γ₀ / 2 ^ k) f x₀))
        + (∫ ω, A 0 ω ∂P - ellH b σ γ₀ f x₀)
        + (ellH b σ (γ₀ / 2 ^ R') f x₀ - ∫ x, f x ∂π) := by
    rw [Finset.sum_sub_distrib, htel]; ring
  rw [hsplit]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ek)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hc : (((R' + 1 : ℕ) : ℝ)) = (R' : ℝ) + 1 := by push_cast; ring
  rw [hc] at hsum e0
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  exact bias_final K ε _ _ _ (R' : ℝ) hK0 hε hε1 (Nat.cast_nonneg _) hsum e0 hell


theorem top_part {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hσ : 0 < σ)
    (f : SDEState d → ℝ) (Kn : ℝ≥0) (hfK : LipschitzWith Kn f)
    (x₀ : SDEState d) (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2))
    (hε : 0 < ε) (R' : ℕ) (hR2 : Upsilon1Sq b σ α x₀ / ε ^ 2 ≤ (2 : ℝ) ^ (R' + 1))
    (τ T : ℝ) (hτ0 : 0 ≤ τ) (hτT : τ < T) :
    MemLp (fun ω => levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T (incr W (γ₀ / 2 ^ R' / 2) ω)) 2 P ∧
    eLpNorm (fun ω => levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T (incr W (γ₀ / 2 ^ R' / 2) ω)) 2 P
      ≤ ENNReal.ofReal (2 * Kn * ε) := by
  have H := LHyp_level hLip hC hα hαL hα1 hγ₀ hγ₀' R'
  have hU1 : 1 ≤ Upsilon1Sq b σ α x₀ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hU0 : 0 < Upsilon1Sq b σ α x₀ := by linarith
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hγl : γ₀ * (L ^ 2 / α) ≤ 1 / 2 := by
    have hγ₀a : γ₀ ≤ α / (2 * L ^ 2) := le_trans hγ₀' (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hγ₀a
    rw [mul_div_assoc', div_le_iff₀ hα]; linarith
  have hη : 0 < γ₀ / 2 ^ R' / 2 := by positivity
  obtain ⟨hm, -⟩ := memLp_var_incr hW hη (levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T)
    (measurable_levAvg H hσ hfK x₀ τ T) (memLp_levAvg H hσ hfK x₀ τ T)
  refine ⟨hm, ?_⟩
  obtain ⟨i2, b2⟩ := sq_levAvg H hσ hfK x₀ hτ0 hτT
  have hint : ∫ ω, levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T (incr W (γ₀ / 2 ^ R' / 2) ω) ^ 2 ∂P
      = ∫ z, levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T z ^ 2 ∂noiseLaw d (γ₀ / 2 ^ R' / 2) :=
    integral_incr1 hW hη (fun z => levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T z ^ 2)
      ((measurable_levAvg H hσ hfK x₀ τ T).pow_const 2).aestronglyMeasurable
  have hlam : γ₀ / 2 ^ R' * (L ^ 2 / α) ≤ ε ^ 2 / Upsilon1Sq b σ α x₀ := by
    have h2R : (0 : ℝ) < 2 ^ R' := by positivity
    have : Upsilon1Sq b σ α x₀ ≤ ε ^ 2 * 2 ^ (R' + 1) := by
      rw [div_le_iff₀ (by positivity)] at hR2; linarith
    rw [pow_succ (2:ℝ) R'] at this
    have h5 := mul_le_mul_of_nonneg_right hγl hU0.le
    rw [show γ₀ / 2 ^ R' * (L ^ 2 / α) = γ₀ * (L ^ 2 / α) / 2 ^ R' by ring,
      div_le_div_iff₀ h2R hU0]
    linarith
  have hM : ∫ ω, levAvg b σ f x₀ (γ₀ / 2 ^ R') τ T (incr W (γ₀ / 2 ^ R' / 2) ω) ^ 2 ∂P
      ≤ 3 * (Kn : ℝ) ^ 2 * ε ^ 2 := by
    rw [hint]
    refine b2.trans ?_
    have h0 : 0 ≤ (Kn : ℝ) ^ 2 := by positivity
    calc (Kn : ℝ) ^ 2 * (γ₀ / 2 ^ R' * (L ^ 2 / α)) * (3 * Upsilon1Sq b σ α x₀)
        ≤ (Kn : ℝ) ^ 2 * (ε ^ 2 / Upsilon1Sq b σ α x₀) * (3 * Upsilon1Sq b σ α x₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam h0) (by positivity)
      _ = 3 * (Kn : ℝ) ^ 2 * ε ^ 2 := by field_simp
  refine (eLpNorm_two_le_sqrt _ (3 * (Kn : ℝ) ^ 2 * ε ^ 2) (by positivity) ?_).trans ?_
  · rw [lintegral_enorm_sq_eq _ hm.integrable_sq]
    exact ENNReal.ofReal_le_ofReal hM
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((Kn : ℝ) * ε)]

end

section
open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

theorem cost_eq_a1 (R : ℕ) (γ₀ c : ℝ) (hγ₀ : 0 < γ₀) :
    cost R γ₀ (fun r => c * (2 : ℝ) ^ (-(r : ℝ))) = c / γ₀ * (1 + 3 / 2 * (R : ℝ)) := by
  unfold cost
  have key : ∀ r ∈ Finset.Icc 1 R, c * (2 : ℝ) ^ (-(r : ℝ)) / (γ₀ / 2 ^ r) +
      c * (2 : ℝ) ^ (-(r : ℝ)) / (γ₀ / 2 ^ (r - 1)) = 3 / 2 * (c / γ₀) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have e1 : (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ r)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have e2 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1, e2]
    have h2 : (0 : ℝ) < 2 ^ (r - 1) := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, Nat.add_sub_cancel]
  ring

theorem cost_le_a1 (R : ℕ) (hR : 1 ≤ R) (γ₀ K : ℝ) (hγ₀ : 0 < γ₀) (hK : 0 ≤ K) :
    cost R γ₀ (fun r => K * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ)))
      ≤ 5 / 2 * K / γ₀ * (R : ℝ) ^ 3 := by
  rw [cost_eq_a1 R γ₀ _ hγ₀]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have : 0 ≤ K / γ₀ := div_nonneg hK hγ₀.le
  have e : K * (R : ℝ) ^ 2 / γ₀ * (1 + 3 / 2 * (R : ℝ)) = K / γ₀ * ((R : ℝ) ^ 2 * (1 + 3 / 2 * R)) := by
    ring
  rw [e]
  have e2 : 5 / 2 * K / γ₀ * (R : ℝ) ^ 3 = K / γ₀ * (5 / 2 * (R : ℝ) ^ 3) := by ring
  rw [e2]
  apply mul_le_mul_of_nonneg_left _ this
  nlinarith [sq_nonneg (R : ℝ)]

end

open MLLangevin.ConvexA2

theorem params_facts (U α ε γ₀ : ℝ) (R : ℕ) (T : ℕ → ℝ) (τ : ℝ) (hU1 : 1 ≤ U) (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) (hγ₀ : 0 < γ₀) (hγ₀h : γ₀ ≤ 1 / 2)
    (hRdef : R = MLLangevin.General.Reps (Real.sqrt U) (1 / 2) ε)
    (hTdef : ∀ r, T r = Real.sqrt U ^ 2 * Real.log γ₀⁻¹ / α
      * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ)))
    (hτdef : τ = 2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log (Real.sqrt U))
    (hyp : 2 * Real.log (Real.sqrt U * ε⁻¹ ^ 2) ≤ Real.log γ₀⁻¹ * (R : ℝ) ^ 2) :
    1 ≤ R ∧ U / ε ^ 2 ≤ (2 : ℝ) ^ R ∧ (2 : ℝ) ^ R < 2 * (U / ε ^ 2) ∧ 0 ≤ τ ∧
    Real.exp (α * τ) = Real.sqrt U / ε ^ 2 ∧
    ∃ G Λ : ℝ, 0 < G ∧ 0.69 < Λ ∧ (∀ r : ℕ, T r = G / 2 ^ r) ∧
      α * G = U * Λ * (R : ℝ) ^ 2 / ε ^ 2 ∧ (∀ r, r < R → 2 * τ < T r) ∧
      (∀ r, r ≤ R → τ < T r) := by
  have hU0 : 0 < U := by linarith
  have hsU : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU0.le
  obtain ⟨hR1, hR2, hR3⟩ := R_facts U ε hU1 hε hε1
  rw [← hRdef] at hR1 hR2 hR3
  obtain ⟨hτ0, hτexp, hτlog⟩ := tau_facts U ε α hU1 hε hε1 hα
  rw [← hτdef] at hτ0 hτexp hτlog
  refine ⟨hR1, hR2, hR3, hτ0, hτexp, ?_⟩
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = Real.log γ₀⁻¹ := ⟨_, rfl⟩
  rw [← hΛdef] at hTdef hyp
  have hlog2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hΛ : Real.log 2 ≤ Λ := by
    rw [hΛdef]
    exact Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hγ₀]; linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨G, hGdef⟩ : ∃ G, G = U * Λ / α * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hGdef]; positivity
  have hαG : α * G = U * Λ * (R : ℝ) ^ 2 / ε ^ 2 := by rw [hGdef]; field_simp
  have hT : ∀ r : ℕ, T r = G / 2 ^ r := fun r => by
    rw [hTdef r, hsU, Real.rpow_neg (by norm_num), Real.rpow_natCast, hGdef, div_eq_mul_inv _ ((2:ℝ) ^ r)]
  have hτΛ : 2 * (α * τ) ≤ Λ * (R : ℝ) ^ 2 := by rw [hτlog]; exact hyp
  have hTR : τ < T R := by
    rw [hT R]
    have h1 : G / (2 * (U / ε ^ 2)) < G / 2 ^ R := div_lt_div_of_pos_left hG0 (by positivity) hR3
    have h2 : G / (2 * (U / ε ^ 2)) = Λ * (R : ℝ) ^ 2 / (2 * α) := by rw [hGdef]; field_simp
    rw [h2] at h1
    have h3 : τ ≤ Λ * (R : ℝ) ^ 2 / (2 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hT2 : ∀ r, r < R → 2 * τ < T r := fun r hr => by
    have : 2 * T R ≤ T r := by
      rw [hT R, hT r]
      have hp : (2 : ℝ) ^ R = 2 ^ (R - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr.le]
      have h1 : (2 : ℝ) ≤ 2 ^ (R - r) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (R - r) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2r : (0:ℝ) < 2 ^ r := by positivity
      rw [hp, ← div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) h2r]
      have hq : 2 * (G / 2 ^ (R - r)) ≤ G := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right hq h2r.le
    linarith
  refine ⟨G, Λ, hG0, by linarith, hT, hαG, hT2, fun r hr => ?_⟩
  rcases Nat.lt_or_ge r R with h | h
  · have := hT2 r h; linarith
  · rw [show r = R by omega]; exact hTR

theorem combine_l2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E Z A : Ω → ℝ) (c K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) (hE : ∀ ω, E ω = Z ω + A ω)
    (hZm : MemLp Z 2 P) (hZv : variance Z P ≤ 480 * K ^ 2 * ε ^ 2)
    (hb : |∫ ω, Z ω ∂P - c| ≤ 100 * K * ε)
    (hAm : MemLp A 2 P) (hAn : eLpNorm A 2 P ≤ ENNReal.ofReal (2 * K * ε)) :
    eLpNorm (fun ω => E ω - c) 2 P ≤ ENNReal.ofReal (150 * K * ε) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, Z ω ∂P := ⟨_, rfl⟩
  rw [← hm] at hb
  have hsplit : (fun ω => E ω - c) = (fun ω => Z ω - m) + (fun _ => m - c) + A := by
    funext ω; simp only [Pi.add_apply, hE]; ring
  rw [hsplit]
  have h1m : AEStronglyMeasurable (fun ω => Z ω - m) P :=
    hZm.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hKe : 0 ≤ K * ε := by positivity
  have e1 : eLpNorm (fun ω => Z ω - m) 2 P ≤ ENNReal.ofReal (22 * K * ε) := by
    refine (eLpNorm_two_le_sqrt _ (variance Z P) (variance_nonneg _ _) ?_).trans ?_
    · rw [hZm.ofReal_variance_eq, evariance, hm]
    · apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (K * ε)]
  have e2 : eLpNorm (fun _ : Ω => m - c) 2 P ≤ ENNReal.ofReal (100 * K * ε) := by
    refine (eLpNorm_two_le_sqrt _ ((m - c) ^ 2) (sq_nonneg _) ?_).trans ?_
    · rw [lintegral_enorm_sq_eq _ (integrable_const _)]
      simp
    · apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_sq_eq_abs]; exact hb
  refine (eLpNorm_add_le (h1m.add aestronglyMeasurable_const) hAm.aestronglyMeasurable
    (by norm_num)).trans ?_
  refine (add_le_add (eLpNorm_add_le h1m aestronglyMeasurable_const (by norm_num)) hAn).trans ?_
  refine (add_le_add (add_le_add e1 e2) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem main_l2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → ℝ≥0 → Ω → SDEState d) (hB : ∀ r, IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hσ : 0 < σ)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d)
    (hX : ∀ x, IsAddSolution b σ (B 0) x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    (f : SDEState d → ℝ) (hf : ∃ K, LipschitzWith K f) (hfπ : Integrable f π)
    (x₀ : SDEState d) (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2))
    (hε : 0 < ε) (hε1 : ε < 1) (R : ℕ)
    (hRdef : R = MLLangevin.General.Reps (Real.sqrt (Upsilon1Sq b σ α x₀)) (1 / 2) ε)
    (T : ℕ → ℝ) (hTdef : ∀ r, T r = Real.sqrt (Upsilon1Sq b σ α x₀) ^ 2 * Real.log γ₀⁻¹ / α
      * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ)))
    (τ : ℝ) (hτdef : τ = 2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log (Real.sqrt (Upsilon1Sq b σ α x₀)))
    (hyp : 2 * Real.log (Real.sqrt (Upsilon1Sq b σ α x₀) * ε⁻¹ ^ 2) ≤ Real.log γ₀⁻¹ * (R : ℝ) ^ 2) :
    eLpNorm (fun ω => estimator b σ x₀ γ₀ R τ T B f ω - ∫ x, f x ∂π) 2 P
      ≤ ENNReal.ofReal (150 * lipConst f * ε) := by
  obtain ⟨hK0, hfK⟩ := lipConst_spec hf
  have hKn : ((lipConst f).toNNReal : ℝ) = lipConst f := Real.coe_toNNReal _ hK0
  have hU1 : 1 ≤ Upsilon1Sq b σ α x₀ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hγ₀h : γ₀ ≤ 1 / 2 := le_trans hγ₀' (min_le_right _ _)
  obtain ⟨hR1, hR2, hR3, hτ0, hτexp, G, Λ, hG0, hΛ, hT, hαG, hT2, hτT⟩ :=
    params_facts _ α ε γ₀ R T τ hU1 hα hε hε1 hγ₀ hγ₀h hRdef hTdef hτdef hyp
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  obtain ⟨hZm, hZv⟩ := var_part P B hB hind b L α σ hLip hC hα hαL hα1 hσ f _ hfK x₀ γ₀ ε hγ₀ hγ₀'
    hε R hRr τ hτ0 T G Λ hG0 hΛ hT hαG hT2
  have hbias := bias_part P B hB b L α σ hLip hC hα hαL hα1 hσ Xsol hX π hπ f _ hfK hfπ x₀ γ₀ ε
    hγ₀ hγ₀' hε hε1 R hR1 hR2 hR3 τ hτ0 hτexp T G Λ hG0 hΛ hT hαG hT2
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨hAm, hAn⟩ := top_part P (B (R' + 1)) (hB (R' + 1)) b L α σ hLip hC hα hαL hα1 hσ f _ hfK
    x₀ γ₀ ε hγ₀ hγ₀' hε R' hR2 τ (T (R' + 1)) hτ0 (hτT (R' + 1) le_rfl)
  rw [hKn] at hZv hbias hAn
  refine combine_l2 P _ _ _ _ (lipConst f) ε hK0 hε (fun ω => ?_) hZm hZv hbias hAm hAn
  rw [estimator_eq b σ x₀ γ₀ hγ₀ (R' + 1) τ T (fun r hr => (hτT r hr).le) B f ω,
    Finset.sum_range_succ]
  rfl


end MLLangevin.ConvexA1

open MLLangevin.ConvexA1
open MLLangevin.ConvexA2

theorem solution : ∃ C₁ : ℝ,
    ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → ℝ≥0 → Ω → SDEState d) (_hB : ∀ r, IsStandardBrownian P (B r))
    (_hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (_hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (_hC : CondC b α) (_hα : 0 < α) (_hαL : α ≤ L) (_hα1 : α ≤ 1) (_hσ : 0 < σ)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d)
    (_hX : ∀ x, IsAddSolution b σ (B 0) x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (_hπ : IsInvDiffusion P Xsol π)
    (f : SDEState d → ℝ) (_hf : ∃ K, LipschitzWith K f) (_hfπ : Integrable f π)
    (x₀ : SDEState d) (γ₀ ε : ℝ) (_hγ₀ : 0 < γ₀) (_hγ₀' : γ₀ ≤ min (α / (2 * L ^ 2)) (1 / 2))
    (_hε : 0 < ε) (_hε1 : ε < 1),
    let Υ₁ := Real.sqrt (Upsilon1Sq b σ α x₀)
    let R := MLLangevin.General.Reps Υ₁ (1 / 2) ε
    let T : ℕ → ℝ := fun r => Υ₁ ^ 2 * Real.log γ₀⁻¹ / α * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 *
      (2 : ℝ) ^ (-(r : ℝ))
    let τ := 2 * α⁻¹ * |Real.log ε| + α⁻¹ * Real.log Υ₁
    2 * Real.log (Υ₁ * ε⁻¹ ^ 2) ≤ Real.log γ₀⁻¹ * (R : ℝ) ^ 2 →
    eLpNorm (fun ω => estimator b σ x₀ γ₀ R τ T B f ω - ∫ x, f x ∂π) 2 P ≤
        ENNReal.ofReal (C₁ * lipConst f * ε) ∧
      cost R γ₀ T ≤ 5 * Real.log γ₀⁻¹ / (2 * α * γ₀) * Υ₁ ^ 2 * ε⁻¹ ^ 2 * (R : ℝ) ^ 3 := by
  refine ⟨150, ?_⟩
  intro d Ω _ P _ B hB hind b L α σ hLip hC hα hαL hα1 hσ Xsol hX π _ hπ f hf hfπ x₀ γ₀ ε hγ₀
    hγ₀' hε hε1 Υ₁ R T τ hyp
  refine ⟨main_l2 P B hB hind b L α σ hLip hC hα hαL hα1 hσ Xsol hX π hπ f hf hfπ x₀ γ₀ ε hγ₀ hγ₀'
    hε hε1 R rfl T (fun r => rfl) τ rfl hyp, ?_⟩
  have hU1 : 1 ≤ Upsilon1Sq b σ α x₀ := (upsilon1_ge b (σ := σ) (α := α) x₀).1
  have hR1 : 1 ≤ R := (R_facts _ ε hU1 hε hε1).1
  have hγ₀h : γ₀ ≤ 1 / 2 := le_trans hγ₀' (min_le_right _ _)
  have hΛ : 0 ≤ Real.log γ₀⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hγ₀]; linarith)
  have hK : 0 ≤ Υ₁ ^ 2 * Real.log γ₀⁻¹ / α * ε⁻¹ ^ 2 := by positivity
  refine (cost_le_a1 R hR1 γ₀ _ hγ₀ hK).trans (le_of_eq ?_)
  ring

