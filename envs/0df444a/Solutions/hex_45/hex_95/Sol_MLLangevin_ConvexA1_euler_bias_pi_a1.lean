-- Prove2me | solution 1 for MLLangevin.ConvexA1.euler_bias_pi_a1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:06:00.915551+00:00
-- url     : https://prove2.me/submissions/ddfb1dad-424b-43a6-b4a7-932e52532c48

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting
import Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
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
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section path
variable {d : ℕ} (b : SDEState d → SDEState d) {L : ℝ} (σ : ℝ) (x0 : SDEState d)
  (w X : ℝ≥0 → SDEState d)

/-- Grid increments of a deterministic path. -/
noncomputable def pincr (w : ℝ≥0 → SDEState d) (η : ℝ) : ℕ → SDEState d :=
  fun k => w (((k + 1 : ℕ) : ℝ) * η).toNNReal - w (((k : ℕ) : ℝ) * η).toNNReal

theorem path_incr_eq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) :
    X c.toNNReal - X a.toNNReal
      = (∫ s in a..c, b (X s.toNNReal)) + σ • (w c.toNNReal - w a.toNNReal) := by
  have hc : 0 ≤ c := ha.trans hac
  have hcont : Continuous (fun s : ℝ => b (X s.toNNReal)) :=
    (continuous_of_normLip b hLip).comp (hXc.comp continuous_real_toNNReal)
  rw [hX c.toNNReal, hX a.toNNReal, Real.coe_toNNReal _ hc, Real.coe_toNNReal _ ha]
  have := intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable (μ := volume) 0 c)
    (hcont.intervalIntegrable (μ := volume) 0 a)
  rw [smul_sub, ← this]
  abel

theorem euler_path_err (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (hw0 : w 0 = 0) (η T δ : ℝ) (hη : 0 < η) (hδ0 : 0 ≤ δ)
    (hδ : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ s + η → t ≤ T → ‖X t.toNNReal - X s.toNNReal‖ ≤ δ)
    (m : ℕ) (hm : (m : ℝ) * η ≤ T) :
    ‖X ((m : ℝ) * η).toNNReal - eulerSeq b σ η x0 (pincr w η) m‖ ≤ ((1 + L * η) ^ m - 1) * δ := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, Real.toNNReal_zero, eulerSeq_zero, pow_zero, sub_self,
      zero_mul]
    rw [hX 0]
    simp [hw0]
  | succ m ih =>
    have hm' : (m : ℝ) * η ≤ T := by
      have : (m : ℝ) * η ≤ ((m + 1 : ℕ) : ℝ) * η := by
        apply mul_le_mul_of_nonneg_right _ hη.le; push_cast; linarith
      linarith
    have ih' := ih hm'
    set a : ℝ := (m : ℝ) * η with ha
    set c : ℝ := ((m + 1 : ℕ) : ℝ) * η with hc
    have ha0 : 0 ≤ a := by positivity
    have hac : c = a + η := by rw [hc, ha]; push_cast; ring
    set Y := eulerSeq b σ η x0 (pincr w η) m with hY
    set e := X a.toNNReal - Y with he
    have hcont : Continuous (fun s : ℝ => b (X s.toNNReal)) :=
      (continuous_of_normLip b hLip).comp (hXc.comp continuous_real_toNNReal)
    have key : X c.toNNReal - eulerSeq b σ η x0 (pincr w η) (m + 1)
        = e + ∫ s in a..c, (b (X s.toNNReal) - b Y) := by
      rw [eulerSeq_succ, ← hY]
      have h1 := path_incr_eq b σ x0 w X hLip hXc hX a c ha0 (by rw [hac]; linarith)
      have h2 : X c.toNNReal = X a.toNNReal + ((∫ s in a..c, b (X s.toNNReal))
          + σ • (w c.toNNReal - w a.toNNReal)) := by rw [← h1]; abel
      rw [h2, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hac]
      simp only [pincr, he]
      rw [show ((m + 1 : ℕ) : ℝ) * η = a + η by rw [← hac]]
      rw [show a + η - a = η by ring]
      abel
    rw [key]
    have hbound : ∀ s ∈ Set.uIoc a c, ‖b (X s.toNNReal) - b Y‖ ≤ L * (δ + ‖e‖) := by
      intro s hs
      rw [Set.uIoc_of_le (by rw [hac]; linarith)] at hs
      obtain ⟨hs1, hs2⟩ := hs
      refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have : X s.toNNReal - Y = (X s.toNNReal - X a.toNNReal) + e := by rw [he]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact hδ a s ha0 hs1.le (by rw [hac] at hs2; linarith) (by
        have : c ≤ T := by rw [hc]; exact hm
        linarith)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [show |c - a| = η by rw [hac, add_sub_cancel_left, abs_of_pos hη]] at hint
    calc ‖e + ∫ s in a..c, (b (X s.toNNReal) - b Y)‖
        ≤ ‖e‖ + L * (δ + ‖e‖) * η := (norm_add_le _ _).trans (add_le_add le_rfl hint)
      _ = (1 + L * η) * ‖e‖ + L * η * δ := by ring
      _ ≤ (1 + L * η) * (((1 + L * η) ^ m - 1) * δ) + L * η * δ := by
          gcongr
      _ = ((1 + L * η) ^ (m + 1) - 1) * δ := by ring

/-- Pathwise convergence of the Euler scheme with steps `h 2^{-k}` to the solution at time `nh`. -/
theorem euler_path_tendsto (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (hw0 : w 0 = 0) (h : ℝ) (hh : 0 < h) (n : ℕ) :
    Tendsto (fun k : ℕ => eulerSeq b σ (h / 2 ^ k) x0 (pincr w (h / 2 ^ k)) (n * 2 ^ k)) atTop
      (𝓝 (X ((n : ℝ) * h).toNNReal)) := by
  set T : ℝ := (n : ℝ) * h with hT
  have hT0 : 0 ≤ T := by positivity
  have hp : Continuous (fun s : ℝ => X s.toNNReal) := hXc.comp continuous_real_toNNReal
  have huc : UniformContinuousOn (fun s : ℝ => X s.toNNReal) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hp.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at huc
  have hmk : ∀ k : ℕ, ((n * 2 ^ k : ℕ) : ℝ) * (h / 2 ^ k) = T := by
    intro k; rw [hT]; push_cast; field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := Real.exp (L * T) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  obtain ⟨δ', hδ'pos, hδ'⟩ := huc (ε / (2 * K)) (by positivity)
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, h / 2 ^ k0 < δ' := by
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (div_pos hδ'pos hh) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k0, ?_⟩
    have h1 : h * (1 / 2) ^ k0 < δ' := by rwa [lt_div_iff₀ hh, mul_comm] at hk0
    calc h / 2 ^ k0 = h * (1 / 2) ^ k0 := by rw [one_div_pow]; ring
      _ < δ' := h1
  refine ⟨k0, fun k hk => ?_⟩
  have hηk : h / 2 ^ k ≤ h / 2 ^ k0 :=
    div_le_div_of_nonneg_left hh.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hη : 0 < h / 2 ^ k := by positivity
  have herr := euler_path_err b σ x0 w X hL hLip hXc hX hw0 (h / 2 ^ k) T (ε / (2 * K)) hη
    (by positivity) (fun s t hs hst hts htT => by
      rw [norm_sub_rev]
      refine hδ' s ⟨hs, by linarith⟩ t ⟨hs.trans hst, htT⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith) (n * 2 ^ k) (by rw [hmk k])
  rw [hmk k] at herr
  rw [dist_comm, dist_eq_norm]
  have hpow : (1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) ≤ K := by
    rw [hK]
    calc (1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) ≤ (Real.exp (L * (h / 2 ^ k))) ^ (n * 2 ^ k) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * (h / 2 ^ k))]) _
      _ = Real.exp (L * T) := by
          rw [← Real.exp_nat_mul, ← hmk k]; congr 1; push_cast; ring
  calc _ ≤ ((1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) - 1) * (ε / (2 * K)) := herr
    _ ≤ K * (ε / (2 * K)) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end path

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section omega
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem brownian_zero_ae {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) :
    ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have h : ∀ i : Fin d, ∀ᵐ ω ∂P, W 0 ω i = 0 := fun i =>
    (hW.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω
  ext i
  simpa using hω i

theorem measurable_eulerChain {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ γ : ℝ) (x : SDEState d) (n : ℕ) : Measurable (eulerChain b σ γ x W n) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have : eulerChain b σ γ x W n = fun ω => eulerSeq b σ γ x (incr W γ ω) n := by
    funext ω; exact eulerChain_eq_incr b σ γ x W n ω
  rw [this]
  exact (measurable_eulerSeq_z b σ γ hbm x n).comp (measurable_incr hW γ)

theorem chain_tendsto_ae {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω) atTop
      (𝓝 (X (gridTime n h) ω)) := by
  filter_upwards [brownian_zero_ae hW] with ω hω
  have := euler_path_tendsto b σ x (fun t => W t ω) (fun t => X t ω) hL hLip (hX.1 ω) (hX.2 ω)
    hω h hh n
  simp_rw [eulerChain_eq_incr]
  exact this

/-- Strong error by telescoping over the dyadic steps `h 2^{-k}` (Fatou in `L²`). -/
theorem strong_error_tsum {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ∑' k : ℕ, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P := by
  set c : ℕ → Ω → SDEState d := fun k => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) with hc
  have hc_succ : ∀ k, c (k + 1) = eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) := by
    intro k; simp only [hc]; congr 1
    · rw [pow_succ, div_div]
    · ring
  have hcm : ∀ k, Measurable (c k) := fun k => measurable_eulerChain hW b hLip σ _ x _
  set F : ℕ → Ω → SDEState d := fun K ω => ∑ k ∈ Finset.range K, (c (k + 1) ω - c k ω) with hF
  have hFtel : ∀ K ω, F K ω = c K ω - c 0 ω := by
    intro K ω; simp only [hF]; exact Finset.sum_range_sub (fun k => c k ω) K
  have hc0 : c 0 = eulerChain b σ h x W n := by simp [hc]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun K => F K ω) atTop
      (𝓝 (X (gridTime n h) ω - eulerChain b σ h x W n ω)) := by
    filter_upwards [chain_tendsto_ae hW b hL hLip σ x X hX h hh n] with ω hω
    simp_rw [hFtel, hc0]
    exact hω.sub tendsto_const_nhds
  have hFm : ∀ K, AEStronglyMeasurable (F K) P := fun K =>
    (Finset.measurable_sum _ fun k _ => (hcm (k + 1)).sub (hcm k)).aestronglyMeasurable
  refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hFm _ hlim).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun K => ?_)
  calc eLpNorm (F K) 2 P
      ≤ ∑ k ∈ Finset.range K, eLpNorm (fun ω => c (k + 1) ω - c k ω) 2 P := by
        have := eLpNorm_sum_le (f := fun k ω => c (k + 1) ω - c k ω) (s := Finset.range K)
          (μ := P) (p := 2) (fun k _ => ((hcm (k + 1)).sub (hcm k)).aestronglyMeasurable)
          (by norm_num)
        convert this using 2
        funext ω; simp [hF]
    _ = ∑ k ∈ Finset.range K, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← eLpNorm_neg]
        congr 1; funext ω; rw [hc_succ]; simp [hc]
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem tsum_sqrt_geom_le (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    ∑' k : ℕ, ENNReal.ofReal (a * Real.sqrt (h / 2 ^ k)) ≤ ENNReal.ofReal (4 * a * Real.sqrt h) := by
  set r : ℝ := Real.sqrt (1 / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / 2 := by rw [hr, Real.sq_sqrt (by norm_num)]
  have hr1 : r < 1 := by nlinarith
  have hr34 : r ≤ 3 / 4 := by nlinarith
  have hpow : ∀ k : ℕ, Real.sqrt ((1 / 2 : ℝ) ^ k) = r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have e : ∀ k : ℕ, ENNReal.ofReal (a * Real.sqrt (h / 2 ^ k))
      = ENNReal.ofReal (a * Real.sqrt h) * ENNReal.ofReal r ^ k := by
    intro k
    rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← hpow k, show h / 2 ^ k = h * (1 / 2) ^ k by rw [one_div_pow]; ring,
      Real.sqrt_mul hh.le]
    ring
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - ENNReal.ofReal r)⁻¹ ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0]
    rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  calc ENNReal.ofReal (a * Real.sqrt h) * (1 - ENNReal.ofReal r)⁻¹
      ≤ ENNReal.ofReal (a * Real.sqrt h) * ENNReal.ofReal 4 := by gcongr
    _ = ENNReal.ofReal (4 * a * Real.sqrt h) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

end omega

theorem strong_error_a1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ENNReal.ofReal (4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  refine (strong_error_tsum hW b hL hLip σ x X hX h hh n).trans ?_
  refine (ENNReal.tsum_le_tsum fun k => h2_bound_omega P W hW b L α σ hLip hC hα hαL x
    (h / 2 ^ k) (by positivity) ((div_le_self hh.le (one_le_pow₀ (by norm_num))).trans hhα)
    (n * 2 ^ k)).trans ?_
  exact tsum_sqrt_geom_le _ h (Real.sqrt_nonneg _) hh

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section inv
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}

theorem euler_contract_exp (b : SDEState d → SDEState d) {L α : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (σ η : ℝ) (hη : 0 < η) (hηα : η ≤ α / (2 * L ^ 2)) (x y : SDEState d) (z : ℕ → SDEState d)
    (m : ℕ) :
    ‖eulerSeq b σ η x z m - eulerSeq b σ η y z m‖
      ≤ Real.exp (-(3 / 4) * α * (m * η)) * ‖x - y‖ := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hηL : η * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hηα; linarith
  have h1 := eulerSeq_contract b σ η hLip hC hα.le hαL hη.le x y z m
  have hq0 : 0 ≤ 1 - 2 * α * η + η ^ 2 * L ^ 2 := by
    nlinarith [sq_nonneg (1 - α * η), mul_le_mul hαL hαL hα.le (hα.le.trans hαL), sq_nonneg η]
  have hq : 1 - 2 * α * η + η ^ 2 * L ^ 2 ≤ Real.exp (-(3 / 2) * α * η) := by
    have := Real.add_one_le_exp (-(3 / 2) * α * η)
    nlinarith
  have h2 : (1 - 2 * α * η + η ^ 2 * L ^ 2) ^ m ≤ Real.exp (-(3 / 2) * α * (m * η)) := by
    calc (1 - 2 * α * η + η ^ 2 * L ^ 2) ^ m ≤ (Real.exp (-(3 / 2) * α * η)) ^ m :=
          pow_le_pow_left₀ hq0 hq m
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : ‖eulerSeq b σ η x z m - eulerSeq b σ η y z m‖ ^ 2
      ≤ (Real.exp (-(3 / 4) * α * (m * η)) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-(3 / 4) * α * (m * η)) = -(3 / 2) * α * (m * η) := by push_cast; ring
    rw [this]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h3

theorem sol_contract (hW : IsStandardBrownian P W) (b : SDEState d → SDEState d) {L α σ : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) (ω : Ω) (hω : W 0 ω = 0)
    (x y : SDEState d) :
    ‖Xsol x (gridTime n h) ω - Xsol y (gridTime n h) ω‖
      ≤ Real.exp (-(3 / 4) * α * (n * h)) * ‖x - y‖ := by
  have hL : 0 ≤ L := hα.le.trans hαL
  have tx := euler_path_tendsto b σ x (fun t => W t ω) (fun t => Xsol x t ω) hL hLip ((hX x).1 ω)
    ((hX x).2 ω) hω h hh n
  have ty := euler_path_tendsto b σ y (fun t => W t ω) (fun t => Xsol y t ω) hL hLip ((hX y).1 ω)
    ((hX y).2 ω) hω h hh n
  refine le_of_tendsto ((tx.sub ty).norm) (Eventually.of_forall fun k => ?_)
  have hηk : h / 2 ^ k ≤ α / (2 * L ^ 2) := (div_le_self hh.le (one_le_pow₀ (by norm_num))).trans hhα
  refine (euler_contract_exp b hLip hC hα hαL σ (h / 2 ^ k) (by positivity) hηk x y _ _).trans
    (le_of_eq ?_)
  congr 3
  push_cast; field_simp

/-- A jointly measurable version of `(x, ω) ↦ X^x_{nh}(ω)`. -/
noncomputable def solVer (W : ℝ≥0 → Ω → SDEState d) (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d)
    (n : ℕ) (h : ℝ) (p : SDEState d × Ω) : SDEState d :=
  if W 0 p.2 = 0 then Xsol p.1 (gridTime n h) p.2 else 0

theorem measurableSet_W0 (hW : IsStandardBrownian P W) : MeasurableSet {ω | W 0 ω = 0} :=
  (hW.1 0) (measurableSet_singleton 0)

theorem measurable_solVer (hW : IsStandardBrownian P W) (b : SDEState d → SDEState d) {L σ : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (h : ℝ) (hh : 0 < h) (n : ℕ) : Measurable (solVer W Xsol n h) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set F : ℕ → SDEState d × Ω → SDEState d := fun k p =>
    if W 0 p.2 = 0 then eulerSeq b σ (h / 2 ^ k) p.1 (incr W (h / 2 ^ k) p.2) (n * 2 ^ k) else 0
    with hF
  have hG : MeasurableSet {p : SDEState d × Ω | W 0 p.2 = 0} :=
    measurable_snd (measurableSet_W0 hW)
  have hFm : ∀ k, Measurable (F k) := by
    intro k
    refine Measurable.ite hG ?_ measurable_const
    exact (measurable_eulerSeq b σ (h / 2 ^ k) hbm (n * 2 ^ k)).comp
      (measurable_fst.prodMk ((measurable_incr hW _).comp measurable_snd))
  refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.2 fun p => ?_)
  by_cases hp : W 0 p.2 = 0
  · simp only [hF, solVer, hp, if_true]
    exact euler_path_tendsto b σ p.1 (fun t => W t p.2) (fun t => Xsol p.1 t p.2) hL hLip
      ((hX p.1).1 p.2) ((hX p.1).2 p.2) hp h hh n
  · simp only [hF, solVer, hp, if_false]
    exact tendsto_const_nhds

theorem solVer_ae (hW : IsStandardBrownian P W) (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d)
    (n : ℕ) (h : ℝ) (x : SDEState d) :
    (fun ω => solVer W Xsol n h (x, ω)) =ᵐ[P] Xsol x (gridTime n h) := by
  filter_upwards [brownian_zero_ae hW] with ω hω
  simp [solVer, hω]

/-- Invariance of `π` for the diffusion, read at the grid time `nh`, as an identity of laws. -/
theorem inv_map_eq [IsProbabilityMeasure P] (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L σ : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (π.prod P).map (solVer W Xsol n h) = π := by
  have hm := measurable_solVer hW b hL hLip Xsol hX h hh n
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), ← hπ (gridTime n h) A hA]
  refine lintegral_congr fun x => ?_
  refine measure_congr ?_
  filter_upwards [solVer_ae hW Xsol n h x] with ω hω
  change (solVer W Xsol n h (x, ω) ∈ A) = (Xsol x (gridTime n h) ω ∈ A)
  rw [hω]

end inv

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section mom
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}

/-- `M₀(x₀)² = |b(x₀)|²(1/L² + 2/α²) + 2σ²d/α`, the uniform second moment of the Euler scheme. -/
noncomputable def M0sq (b : SDEState d → SDEState d) (L α σ : ℝ) (x₀ : SDEState d) : ℝ :=
  ‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α

/-- `c(x₀)² = (3/2)(L²α⁻³|b(x₀)|² + L²σ²α⁻²d)`, the (H₂) constant for `𝔞 = 1`. -/
noncomputable def c2sq (b : SDEState d → SDEState d) (L α σ : ℝ) (x₀ : SDEState d) : ℝ :=
  3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))

theorem incr_law [IsProbabilityMeasure P] (hW : IsStandardBrownian P W) (h : ℝ) (hh : 0 < h) :
    P.map (incr W h) = noiseLaw d h :=
  brownian_grid_increments_iid P W hW h hh

theorem M0sq_nonneg (b : SDEState d → SDEState d) (L α σ : ℝ) (hα : 0 < α) (x₀ : SDEState d) :
    0 ≤ M0sq b L α σ x₀ := by unfold M0sq; positivity

theorem c2sq_nonneg (b : SDEState d → SDEState d) (L α σ : ℝ) (hα : 0 < α) (x₀ : SDEState d) :
    0 ≤ c2sq b L α σ x₀ := by unfold c2sq; positivity

theorem chain_moment_omega [IsProbabilityMeasure P] (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (x₀ : SDEState d)
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => eulerChain b σ h x₀ W n ω - x₀) 2 P
      ≤ ENNReal.ofReal (Real.sqrt (M0sq b L α σ x₀)) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hfun : (fun ω => eulerChain b σ h x₀ W n ω - x₀)
      = (fun z => eulerSeq b σ h x₀ z n - x₀) ∘ incr W h := by
    funext ω; simp only [Function.comp_apply]; rw [eulerChain_eq_incr]
  have hFm : Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x₀ z n - x₀) :=
    (measurable_eulerSeq_z b σ h hbm x₀ n).sub measurable_const
  rw [hfun, ← eLpNorm_map_measure hFm.aestronglyMeasurable (measurable_incr hW h).aemeasurable,
    incr_law hW h hh]
  have hmom := eulerSeq_moment b σ h hLip hC hα hαL hh hhα x₀ x₀ n
  rw [sub_self, norm_zero] at hmom
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at hmom
  exact eLpNorm_two_le_of_lintegral _ _ (M0sq_nonneg b L α σ hα x₀) hmom

theorem aesm_sol (hW : IsStandardBrownian P W) (b : SDEState d → SDEState d) {L σ : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (h : ℝ) (hh : 0 < h) (n : ℕ) (x : SDEState d) :
    AEStronglyMeasurable (Xsol x (gridTime n h)) P :=
  (((measurable_solVer hW b hL hLip Xsol hX h hh n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr (solVer_ae hW Xsol n h x)

theorem sol_moment [IsProbabilityMeasure P] (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (x₀ : SDEState d) (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => Xsol x₀ (gridTime n h) ω - x₀) 2 P
      ≤ ENNReal.ofReal (4 * Real.sqrt (c2sq b L α σ x₀) * Real.sqrt h
          + Real.sqrt (M0sq b L α σ x₀)) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  have e : (fun ω => Xsol x₀ (gridTime n h) ω - x₀)
      = (fun ω => Xsol x₀ (gridTime n h) ω - eulerChain b σ h x₀ W n ω)
        + (fun ω => eulerChain b σ h x₀ W n ω - x₀) := by
    funext ω; simp
  have hm := measurable_eulerChain hW b hLip σ h x₀ n
  rw [e]
  refine (eLpNorm_add_le ((aesm_sol hW b hL hLip Xsol hX h hh n x₀).sub hm.aestronglyMeasurable)
    (hm.sub measurable_const).aestronglyMeasurable (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)]
  gcongr
  · exact strong_error_a1 hW b L α σ hLip hC hα hαL x₀ (Xsol x₀) (hX x₀) h hh hhα n
  · exact chain_moment_omega hW b L α σ hLip hC hα hαL x₀ h hh hhα n

theorem lintegral_enorm_le_of_eLpNorm [IsProbabilityMeasure P] {F : Ω → SDEState d}
    (hF : AEStronglyMeasurable F P) {a : ℝ} (h : eLpNorm F 2 P ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ‖F ω‖ₑ ∂P ≤ ENNReal.ofReal a := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hF).trans h

end mom

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section pimom
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}

theorem solVer_contract (hW : IsStandardBrownian P W) (b : SDEState d → SDEState d) {L α σ : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) (ω : Ω) (x y : SDEState d) :
    ‖solVer W Xsol n h (x, ω) - solVer W Xsol n h (y, ω)‖
      ≤ Real.exp (-(3 / 4) * α * (n * h)) * ‖x - y‖ := by
  by_cases hω : W 0 ω = 0
  · simp only [solVer, hω, if_true]
    exact sol_contract hW b hLip hC hα hαL Xsol hX h hh hhα n ω hω x y
  · simp only [solVer, hω, if_false, sub_self, norm_zero]; positivity

/-- First moment of the invariant law `π`, by truncation. -/
theorem pi_first_moment [IsProbabilityMeasure P] (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    (x₀ : SDEState d) (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) :
    ∫⁻ y, ‖y - x₀‖ₑ ∂π ≤ ENNReal.ofReal (4 * Real.sqrt (c2sq b L α σ x₀) * Real.sqrt h
          + Real.sqrt (M0sq b L α σ x₀)) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  set C₁ := 4 * Real.sqrt (c2sq b L α σ x₀) * Real.sqrt h + Real.sqrt (M0sq b L α σ x₀) with hC₁
  -- truncated bound for every `R` and every `n`
  have key : ∀ (R : ℕ) (n : ℕ), ∫⁻ y, min ‖y - x₀‖ₑ (R : ℝ≥0∞) ∂π
      ≤ ∫⁻ x, min (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) (R : ℝ≥0∞) ∂π
        + ENNReal.ofReal C₁ := by
    intro R n
    set Y := solVer W Xsol n h with hY
    have hYm : Measurable Y := measurable_solVer hW b hL hLip Xsol hX h hh n
    have hg : Measurable (fun y : SDEState d => min ‖y - x₀‖ₑ (R : ℝ≥0∞)) :=
      ((measurable_id.sub measurable_const).enorm).min measurable_const
    conv_lhs => rw [← inv_map_eq hW b hL hLip Xsol hX π hπ h hh n]
    rw [lintegral_map hg hYm, lintegral_prod (fun p => min ‖Y p - x₀‖ₑ (R : ℝ≥0∞)) (hg.comp hYm).aemeasurable]
    have hmom := lintegral_enorm_le_of_eLpNorm
      ((aesm_sol hW b hL hLip Xsol hX h hh n x₀).sub aestronglyMeasurable_const)
      (sol_moment hW b L α σ hLip hC hα hαL Xsol hX x₀ h hh hhα n)
    have hY0 : ∫⁻ ω, ‖Y (x₀, ω) - x₀‖ₑ ∂P ≤ ENNReal.ofReal C₁ := by
      refine le_of_eq_of_le (lintegral_congr_ae ?_) hmom
      filter_upwards [solVer_ae hW Xsol n h x₀] with ω hω
      simp only [hY]; rw [hω]; rfl
    have hY0m : Measurable (fun ω => ‖Y (x₀, ω) - x₀‖ₑ) :=
      ((hYm.comp (measurable_const.prodMk measurable_id)).sub measurable_const).enorm
    calc ∫⁻ x, ∫⁻ ω, min ‖Y (x, ω) - x₀‖ₑ (R : ℝ≥0∞) ∂P ∂π
        ≤ ∫⁻ x, ∫⁻ ω, (min (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖))
            (R : ℝ≥0∞) + ‖Y (x₀, ω) - x₀‖ₑ) ∂P ∂π := by
          refine lintegral_mono fun x => lintegral_mono fun ω => ?_
          have h1 : ‖Y (x, ω) - x₀‖ ≤ Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖
              + ‖Y (x₀, ω) - x₀‖ := by
            have := solVer_contract hW b hLip hC hα hαL Xsol hX h hh hhα n ω x x₀
            calc ‖Y (x, ω) - x₀‖ ≤ ‖Y (x, ω) - Y (x₀, ω)‖ + ‖Y (x₀, ω) - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ _ := by gcongr
          have h2 : ‖Y (x, ω) - x₀‖ₑ ≤ ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)
              + ‖Y (x₀, ω) - x₀‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal h1
          calc min ‖Y (x, ω) - x₀‖ₑ (R : ℝ≥0∞)
              ≤ min (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)
                + ‖Y (x₀, ω) - x₀‖ₑ) (R : ℝ≥0∞) := min_le_min_right _ h2
            _ ≤ _ := by
                rcases le_total (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖))
                  (R : ℝ≥0∞) with hc | hc
                · rw [min_eq_left hc]; exact min_le_left _ _
                · rw [min_eq_right hc]; exact (min_le_right _ _).trans le_self_add
      _ = ∫⁻ x, (min (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) (R : ℝ≥0∞)
            + ∫⁻ ω, ‖Y (x₀, ω) - x₀‖ₑ ∂P) ∂π := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x, (min (ENNReal.ofReal (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) (R : ℝ≥0∞)
            + ENNReal.ofReal C₁) ∂π := lintegral_mono fun x => by gcongr
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  -- let `n → ∞`
  have hR : ∀ R : ℕ, ∫⁻ y, min ‖y - x₀‖ₑ (R : ℝ≥0∞) ∂π ≤ ENNReal.ofReal C₁ := by
    intro R
    have hlim : Tendsto (fun n : ℕ => ∫⁻ x, min (ENNReal.ofReal
        (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) (R : ℝ≥0∞) ∂π) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := π)
        (F := fun n : ℕ => fun x => min (ENNReal.ofReal
          (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) (R : ℝ≥0∞)) (f := fun _ => 0)
        (fun _ => (R : ℝ≥0∞))
        (fun n => (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (measurable_id.sub measurable_const).norm)).min measurable_const)
        (fun n => Eventually.of_forall fun x => min_le_right _ _)
        (by rw [lintegral_const]; simp)
        (Eventually.of_forall fun x => by
          have he : Tendsto (fun n : ℕ => Real.exp (-(3 / 4) * α * (n * h))) atTop (𝓝 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            have : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_mul_const hh
            have hc : -(3 / 4) * α < 0 := by nlinarith
            simpa [mul_assoc] using this.const_mul_atTop_of_neg hc
          have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal
              (Real.exp (-(3 / 4) * α * (n * h)) * ‖x - x₀‖)) atTop (𝓝 0) := by
            have := (ENNReal.tendsto_ofReal (he.mul_const ‖x - x₀‖))
            simpa using this
          have h3 := h2.min (tendsto_const_nhds (x := (R : ℝ≥0∞)))
          simpa using h3)
      simpa using this
    have := hlim.add_const (ENNReal.ofReal C₁)
    rw [zero_add] at this
    exact ge_of_tendsto this (Eventually.of_forall fun n => key R n)
  -- monotone convergence in `R`
  have hsup : ∀ y : SDEState d, ‖y - x₀‖ₑ = ⨆ R : ℕ, min ‖y - x₀‖ₑ (R : ℝ≥0∞) := by
    intro y
    refine le_antisymm ?_ (iSup_le fun R => min_le_left _ _)
    obtain ⟨R, hR⟩ := ENNReal.exists_nat_gt (enorm_ne_top (x := y - x₀))
    exact le_iSup_of_le R (le_of_eq (min_eq_left hR.le).symm)
  have hmeas : ∀ R : ℕ, Measurable (fun y : SDEState d => min ‖y - x₀‖ₑ (R : ℝ≥0∞)) := fun R =>
    ((measurable_id.sub measurable_const).enorm).min measurable_const
  have hmono : Monotone (fun (R : ℕ) (y : SDEState d) => min ‖y - x₀‖ₑ (R : ℝ≥0∞)) := by
    intro R R' hRR' y
    exact min_le_min_left _ (by exact_mod_cast hRR')
  calc ∫⁻ y, ‖y - x₀‖ₑ ∂π = ∫⁻ y, ⨆ R : ℕ, min ‖y - x₀‖ₑ (R : ℝ≥0∞) ∂π :=
        lintegral_congr fun y => hsup y
    _ = ⨆ R : ℕ, ∫⁻ y, min ‖y - x₀‖ₑ (R : ℝ≥0∞) ∂π := lintegral_iSup hmeas hmono
    _ ≤ _ := iSup_le hR

end pimom

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section bias
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}

theorem integrable_lip_of_lintegral [IsProbabilityMeasure P] {F : Ω → SDEState d}
    (hF : AEStronglyMeasurable F P) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) (hfin : ∫⁻ ω, ‖F ω - x₀‖ₑ ∂P ≠ ∞) :
    Integrable (fun ω => f (F ω)) P := by
  have hn : Integrable (fun ω => ‖F ω - x₀‖) P :=
    ⟨(hF.sub aestronglyMeasurable_const).norm, by
      simpa [HasFiniteIntegral, enorm_norm] using hfin.lt_top⟩
  refine Integrable.mono' ((integrable_const |f x₀|).add (hn.const_mul K))
    (hf.continuous.comp_aestronglyMeasurable hF) (Eventually.of_forall fun ω => ?_)
  have := hf.dist_le_mul (F ω) x₀
  rw [Real.dist_eq, dist_eq_norm] at this
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have : |f (F ω)| ≤ |f x₀| + |f (F ω) - f x₀| := by
    have := abs_add_le (f x₀) (f (F ω) - f x₀); simpa using this
  linarith

theorem abs_integral_lip_sub_le [IsProbabilityMeasure P] {F G : Ω → SDEState d}
    (hF : AEStronglyMeasurable F P) (hG : AEStronglyMeasurable G P)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hFi : Integrable (fun ω => f (F ω)) P) (hGi : Integrable (fun ω => f (G ω)) P)
    {a : ℝ} (ha : 0 ≤ a) (hFG : ∫⁻ ω, ‖F ω - G ω‖ₑ ∂P ≤ ENNReal.ofReal a) :
    |∫ ω, f (F ω) ∂P - ∫ ω, f (G ω) ∂P| ≤ K * a := by
  rw [← integral_sub hFi hGi]
  have hn : Integrable (fun ω => ‖F ω - G ω‖) P :=
    ⟨(hF.sub hG).norm, by
      have : ∫⁻ ω, ‖F ω - G ω‖ₑ ∂P < ∞ := hFG.trans_lt ENNReal.ofReal_lt_top
      simpa [HasFiniteIntegral, enorm_norm] using this⟩
  calc |∫ ω, (f (F ω) - f (G ω)) ∂P| ≤ ∫ ω, K * ‖F ω - G ω‖ ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hn.const_mul _) (Eventually.of_forall fun ω => ?_)
        have := hf.dist_le_mul (F ω) (G ω)
        rwa [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs] at this
    _ = K * ∫ ω, ‖F ω - G ω‖ ∂P := integral_const_mul _ _
    _ ≤ K * a := by
        gcongr
        rw [integral_norm_eq_lintegral_enorm (f := fun ω => F ω - G ω) (hF.sub hG)]
        exact ENNReal.toReal_le_of_le_ofReal ha hFG

/-- `π(f)` is approximated by `E f(X^{x₀}_{mh})`, exponentially fast in `m`. -/
theorem pi_vs_sol [IsProbabilityMeasure P] (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfπ : Integrable f π)
    (x₀ : SDEState d) (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (m : ℕ) :
    |∫ y, f y ∂π - ∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P|
      ≤ K * (Real.exp (-(3 / 4) * α * (m * h)) * (4 * Real.sqrt (c2sq b L α σ x₀) * Real.sqrt h
          + Real.sqrt (M0sq b L α σ x₀))) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  set C₁ := 4 * Real.sqrt (c2sq b L α σ x₀) * Real.sqrt h + Real.sqrt (M0sq b L α σ x₀) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set e := Real.exp (-(3 / 4) * α * (m * h)) with he
  set Y := solVer W Xsol m h with hY
  have hYm : Measurable Y := measurable_solVer hW b hL hLip Xsol hX h hh m
  have hmap := inv_map_eq hW b hL hLip Xsol hX π hπ h hh m
  -- moment of `Y(x₀, ·)`
  have hmom := lintegral_enorm_le_of_eLpNorm
      ((aesm_sol hW b hL hLip Xsol hX h hh m x₀).sub aestronglyMeasurable_const)
      (sol_moment hW b L α σ hLip hC hα hαL Xsol hX x₀ h hh hhα m)
  have hY0 : ∫⁻ ω, ‖Y (x₀, ω) - x₀‖ₑ ∂P ≤ ENNReal.ofReal C₁ := by
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hmom
    filter_upwards [solVer_ae hW Xsol m h x₀] with ω hω
    simp only [hY]; rw [hω]; rfl
  have hYxm : ∀ x, Measurable (fun ω => Y (x, ω)) := fun x =>
    hYm.comp (measurable_const.prodMk measurable_id)
  -- integrability of `f (Y (x, ·))` for every `x`
  have hfin : ∀ x, ∫⁻ ω, ‖Y (x, ω) - x₀‖ₑ ∂P ≠ ∞ := by
    intro x
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (e * ‖x - x₀‖) + ENNReal.ofReal C₁)
      (by simp) ?_
    calc ∫⁻ ω, ‖Y (x, ω) - x₀‖ₑ ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (e * ‖x - x₀‖) + ‖Y (x₀, ω) - x₀‖ₑ) ∂P := by
          refine lintegral_mono fun ω => ?_
          have := solVer_contract hW b hLip hC hα hαL Xsol hX h hh hhα m ω x x₀
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖Y (x, ω) - x₀‖ ≤ ‖Y (x, ω) - Y (x₀, ω)‖ + ‖Y (x₀, ω) - x₀‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal (e * ‖x - x₀‖) + ∫⁻ ω, ‖Y (x₀, ω) - x₀‖ₑ ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr
  have hfY : ∀ x, Integrable (fun ω => f (Y (x, ω))) P := fun x =>
    integrable_lip_of_lintegral (hYxm x).aestronglyMeasurable hf x₀ (hfin x)
  -- the identity `π(f) = ∫ φ dπ`
  have hfint : Integrable (fun p => f (Y p)) (π.prod P) := by
    have : Integrable f ((π.prod P).map Y) := by rw [hmap]; exact hfπ
    exact (integrable_map_measure hf.continuous.aestronglyMeasurable hYm.aemeasurable).1 this
  have hid : ∫ y, f y ∂π = ∫ x, ∫ ω, f (Y (x, ω)) ∂P ∂π := by
    conv_lhs => rw [← hmap]
    rw [integral_map hYm.aemeasurable (by rw [hmap]; exact hf.continuous.aestronglyMeasurable)]
    exact integral_prod _ hfint
  have hφint : Integrable (fun x => ∫ ω, f (Y (x, ω)) ∂P) π := hfint.integral_prod_left
  have hsol : ∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P = ∫ ω, f (Y (x₀, ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [solVer_ae hW Xsol m h x₀] with ω hω
    simp only [hY]; rw [hω]
  -- first moment of `π`
  have hpm := pi_first_moment hW b L α σ hLip hC hα hαL Xsol hX π hπ x₀ h hh hhα
  have hnorm_int : Integrable (fun x => ‖x - x₀‖) π :=
    ⟨(measurable_id.sub measurable_const).norm.aestronglyMeasurable, by
      have : ∫⁻ y, ‖y - x₀‖ₑ ∂π < ∞ := hpm.trans_lt ENNReal.ofReal_lt_top
      simpa [HasFiniteIntegral, enorm_norm] using this⟩
  have hint_norm : ∫ x, ‖x - x₀‖ ∂π ≤ C₁ := by
    rw [integral_norm_eq_lintegral_enorm (f := fun x : SDEState d => x - x₀)
      (measurable_id.sub measurable_const).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC₁0 hpm
  rw [hid, hsol]
  have e2 : ∫ ω, f (Y (x₀, ω)) ∂P = ∫ x, (∫ ω, f (Y (x₀, ω)) ∂P) ∂π := by
    rw [integral_const, probReal_univ, one_smul]
  rw [e2, ← integral_sub hφint (integrable_const _)]
  calc |∫ x, (∫ ω, f (Y (x, ω)) ∂P - ∫ ω, f (Y (x₀, ω)) ∂P) ∂π|
      ≤ ∫ x, K * (e * ‖x - x₀‖) ∂π := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hnorm_int.const_mul e).const_mul _)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        have := abs_integral_lip_sub_le (hYxm x).aestronglyMeasurable
          (hYxm x₀).aestronglyMeasurable hf (hfY x) (hfY x₀) (a := e * ‖x - x₀‖) (by positivity)
          (by
            calc ∫⁻ ω, ‖Y (x, ω) - Y (x₀, ω)‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (e * ‖x - x₀‖) ∂P := by
                  refine lintegral_mono fun ω => ?_
                  rw [← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal
                    (solVer_contract hW b hLip hC hα hαL Xsol hX h hh hhα m ω x x₀)
              _ = _ := by rw [lintegral_const, measure_univ, mul_one])
        exact this
    _ = K * (e * ∫ x, ‖x - x₀‖ ∂π) := by rw [integral_const_mul, integral_const_mul]
    _ ≤ K * (e * C₁) := by gcongr

end bias

end

open MLLangevin.ConvexA2


end MLLangevin.ConvexA1

open MLLangevin.ConvexA1
open MLLangevin.ConvexA2

/-- Bias of the Euler scheme with respect to the invariant law of the diffusion (`𝔞 = 1`,
`δ = 1/2`): for every `n`, `|E f(X̄^{h,x₀}_{nh}) − π(f)| ≤ K (qⁿ M₀ + 4 c √h)` with
`q = √(1 − 2αh + h²L²)`. -/
theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfπ : Integrable f π)
    (x₀ : SDEState d) (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    |∫ z, f (eulerSeq b σ h x₀ z n) ∂noiseLaw d h - ∫ y, f y ∂π|
      ≤ K * (Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
        + 4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  have hL' : 0 < L := lt_of_lt_of_le hα hαL
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  set M := Real.sqrt (M0sq b L α σ x₀) with hM
  have hM' : M = Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := rfl
  set c := Real.sqrt (c2sq b L α σ x₀) with hc
  have hc' : c = Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) := rfl
  rw [← hM', ← hc']
  set C₁ := 4 * c * Real.sqrt h + M with hC₁
  obtain ⟨ℓ, hℓ⟩ := ell_exists (σ := σ) hLip hC hα hαL hh hhα hf x₀
  set m_ : ℕ → ℝ := fun m => ∫ z, f (eulerSeq b σ h x₀ z m) ∂noiseLaw d h with hm_
  -- per-`m` bound
  have hstep : ∀ m : ℕ, |ℓ - ∫ y, f y ∂π|
      ≤ K * q ^ m * M + K * (4 * c * Real.sqrt h)
        + K * (Real.exp (-(3 / 4) * α * (m * h)) * C₁) := by
    intro m
    have h1 : |m_ m - ℓ| ≤ K * q ^ m * M := hℓ m
    -- transfer to `Ω`
    have hchain : m_ m = ∫ ω, f (eulerChain b σ h x₀ W m ω) ∂P := by
      simp only [hm_]
      have hsm : AEStronglyMeasurable (fun z => f (eulerSeq b σ h x₀ z m)) (P.map (incr W h)) :=
        (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h hbm x₀ m)).aestronglyMeasurable
      rw [← incr_law hW h hh, integral_map (measurable_incr hW h).aemeasurable hsm]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [eulerChain_eq_incr]
    have hFm := (measurable_eulerChain hW b hLip σ h x₀ m).aestronglyMeasurable (μ := P)
    have hGm := aesm_sol hW b hL hLip Xsol hX h hh m x₀
    have hFfin := lintegral_enorm_le_of_eLpNorm (hFm.sub aestronglyMeasurable_const)
      (chain_moment_omega hW b L α σ hLip hC hα hαL x₀ h hh hhα m)
    have hGfin := lintegral_enorm_le_of_eLpNorm (hGm.sub aestronglyMeasurable_const)
      (sol_moment hW b L α σ hLip hC hα hαL Xsol hX x₀ h hh hhα m)
    have hFi := integrable_lip_of_lintegral hFm hf x₀ (ne_top_of_le_ne_top (by simp) hFfin)
    have hGi := integrable_lip_of_lintegral hGm hf x₀ (ne_top_of_le_ne_top (by simp) hGfin)
    have h2 : |m_ m - ∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P| ≤ K * (4 * c * Real.sqrt h) := by
      rw [hchain]
      refine abs_integral_lip_sub_le hFm hGm hf hFi hGi (by positivity) ?_
      refine lintegral_enorm_le_of_eLpNorm (hFm.sub hGm) ?_
      rw [eLpNorm_sub_comm]
      exact strong_error_a1 hW b L α σ hLip hC hα hαL x₀ (Xsol x₀) (hX x₀) h hh hhα m
    have h3 := pi_vs_sol hW b L α σ hLip hC hα hαL Xsol hX π hπ hf hfπ x₀ h hh hhα m
    calc |ℓ - ∫ y, f y ∂π| ≤ |m_ m - ℓ| + |m_ m - ∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P|
          + |∫ y, f y ∂π - ∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P| := by
          have := abs_sub_le ℓ (m_ m) (∫ y, f y ∂π)
          have h4 := abs_sub_le (m_ m) (∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P) (∫ y, f y ∂π)
          rw [abs_sub_comm ℓ (m_ m)] at this
          rw [abs_sub_comm (∫ ω, f (Xsol x₀ (gridTime m h) ω) ∂P) (∫ y, f y ∂π)] at h4
          linarith
      _ ≤ _ := by gcongr
  -- limit `m → ∞`
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    have hhL : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
    have hpos : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (1 - α * h), mul_le_mul hαL hαL hα.le hL, sq_nonneg h]
    have := Real.sqrt_lt_sqrt hpos (show 1 - 2 * α * h + h ^ 2 * L ^ 2 < 1 by nlinarith)
    rwa [Real.sqrt_one] at this
  have hlim : Tendsto (fun m : ℕ => K * q ^ m * M + K * (4 * c * Real.sqrt h)
      + K * (Real.exp (-(3 / 4) * α * (m * h)) * C₁)) atTop (𝓝 (K * (4 * c * Real.sqrt h))) := by
    have he : Tendsto (fun m : ℕ => Real.exp (-(3 / 4) * α * (m * h))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have : Tendsto (fun m : ℕ => (m : ℝ) * h) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hh
      have hc : -(3 / 4) * α < 0 := by nlinarith
      simpa [mul_assoc] using this.const_mul_atTop_of_neg hc
    have hqm := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have := ((hqm.const_mul (K : ℝ)).mul_const M).add_const (K * (4 * c * Real.sqrt h))
      |>.add ((he.mul_const C₁).const_mul (K : ℝ))
    simpa using this
  have hℓπ : |ℓ - ∫ y, f y ∂π| ≤ K * (4 * c * Real.sqrt h) :=
    ge_of_tendsto hlim (Eventually.of_forall hstep)
  calc |m_ n - ∫ y, f y ∂π| ≤ |m_ n - ℓ| + |ℓ - ∫ y, f y ∂π| := abs_sub_le _ _ _
    _ ≤ K * q ^ n * M + K * (4 * c * Real.sqrt h) := add_le_add (hℓ n) hℓπ
    _ = _ := by ring

