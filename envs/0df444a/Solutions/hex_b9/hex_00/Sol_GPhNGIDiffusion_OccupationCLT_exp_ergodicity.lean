-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.exp_ergodicity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:22:15.040841+00:00
-- url     : https://prove2.me/submissions/605eaf71-d460-48b1-acb1-84dd778661c5

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_f1.hex_7d.Thm_GPhNGIDiffusion_OccupationCLT_harris_contraction
import Theorems.hex_c4.hex_92.Thm_GPhNGIDiffusion_OccupationCLT_lemma_A_1_moments
import Theorems.hex_22.hex_09.Thm_GPhNGIDiffusion_OccupationCLT_minorization


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma X_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) : Measurable (X x t) :=
  (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hX.2.2 x).2.1 t

lemma sg_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (t : ℝ≥0) : Measurable (semigroup P X t φ) :=
  (markov_property M P B X hX φ hφ ⟨1, hb⟩ 0 0 t (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).1

/-- Semigroup property `P_{t+s} φ = P_t (P_s φ)`. -/
lemma sg_add (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) φ x = semigroup P X t (semigroup P X s φ) x := by
  have h := (markov_property M P B X hX φ hφ ⟨1, hb⟩ x t s (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [one_mul] at h
  exact h

lemma sg_bound (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (φ : E d → ℝ) (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) (x : E d) : |semigroup P X t φ x| ≤ 1 := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => φ (X x t ω)) (C := 1)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [Real.norm_eq_abs] using this

lemma sg_smul (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (φ : E d → ℝ) (K : ℝ) (t : ℝ≥0)
    (x : E d) : semigroup P X t (fun y => K * φ y) x = K * semigroup P X t φ x := by
  unfold semigroup; rw [integral_const_mul]

/-- Invariance at the level of bounded functions: `∫ P_t φ dμ = ∫ φ dμ`. -/
lemma inv_integral (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) :
    ∫ y, semigroup P X t φ y ∂μ = ∫ y, φ y ∂μ := by
  have hP : IsProbabilityMeasure P := hX.1
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  have hj := IM4.joint_meas M B X hX.2.2 hXm t
  set ψ : E d → ℝ := fun y => φ y + 1 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by have := (abs_le.1 (hb y)).1; simp only [hψ]; linarith
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψb : ∀ y, ψ y ≤ 2 := fun y => by have := (abs_le.1 (hb y)).2; simp only [hψ]; linarith
  have hinv := IM4.invariant_lintegral P X t hj μ hμ (fun y => ENNReal.ofReal (ψ y))
    (ENNReal.measurable_ofReal.comp hψm)
  have hint : ∀ y, Integrable (fun ω => ψ (X y t ω)) P := fun y =>
    Integrable.of_bound (hψm.comp (hXm y t)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψb _)
  have hinner : ∀ y, ∫⁻ ω, ENNReal.ofReal (ψ (X y t ω)) ∂P =
      ENNReal.ofReal (semigroup P X t ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hint y) (Eventually.of_forall fun ω => hψ0 _)).symm
  simp_rw [hinner] at hinv
  have hSψ : ∀ y, semigroup P X t ψ y = semigroup P X t φ y + 1 := by
    intro y; unfold semigroup
    have hφi : Integrable (fun ω => φ (X y t ω)) P := by
      have := (hint y).sub (integrable_const (1 : ℝ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [hψ]
    simp only [hψ]; rw [integral_add hφi (integrable_const 1)]; simp
  have hSm := sg_meas M P B X hX φ hφ hb t
  have hSb := sg_bound P X φ hb t
  have hSψ0 : ∀ y, 0 ≤ semigroup P X t ψ y := fun y => by
    rw [hSψ]; have := (abs_le.1 (hSb y)).1; linarith
  have hiS : Integrable (fun y => semigroup P X t ψ y) μ :=
    Integrable.of_bound (by
      have : Measurable (fun y => semigroup P X t ψ y) := by
        simp_rw [hSψ]; exact hSm.add measurable_const
      exact this.aestronglyMeasurable) 2
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hSψ0 y), hSψ]
        have := (abs_le.1 (hSb y)).2; linarith)
  have hiψ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable 2
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]; exact hψb y)
  rw [← ofReal_integral_eq_lintegral_ofReal hiS (Eventually.of_forall hSψ0),
    ← ofReal_integral_eq_lintegral_ofReal hiψ (Eventually.of_forall hψ0)] at hinv
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hSψ0) (integral_nonneg hψ0)).1 hinv
  have hφμ : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hSμ : Integrable (semigroup P X t φ) μ := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSb y)
  simp_rw [hSψ] at heq
  simp only [hψ] at heq
  rw [integral_add hSμ (integrable_const 1), integral_add hφμ (integrable_const 1)] at heq
  linarith

end GPhNGIDiffusion.OccupationCLT.EE


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Contraction of the iterates for bounded `ψ`. -/
lemma iterate_bound (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (V : E d → ℝ) (ab β : ℝ)
    (hab : 0 < ab) (hβ : 0 < β) (hV0 : ∀ y, 0 ≤ V y)
    (hH : ∀ φ : E d → ℝ, Measurable φ → (∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) →
      ∀ x y, |semigroup P X 1 φ x - semigroup P X 1 φ y| ≤ ab * (2 + β * V x + β * V y)) :
    ∀ n : ℕ, ∀ ψ : E d → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ 1) → ∀ x y,
      |semigroup P X n ψ x - semigroup P X n ψ y| ≤ ab ^ n * (2 + β * V x + β * V y) := by
  have hP : IsProbabilityMeasure P := hX.1
  intro n
  induction n with
  | zero =>
    intro ψ _ hb x y
    have h1 := sg_bound P X ψ hb 0 x
    have h2 := sg_bound P X ψ hb 0 y
    have : 0 ≤ β * V x + β * V y := by have := hV0 x; have := hV0 y; positivity
    simp only [Nat.cast_zero, pow_zero, one_mul]
    calc |semigroup P X 0 ψ x - semigroup P X 0 ψ y|
        ≤ |semigroup P X 0 ψ x| + |semigroup P X 0 ψ y| := abs_sub _ _
      _ ≤ 2 + β * V x + β * V y := by linarith
  | succ n ih =>
    intro ψ hψ hb x y
    set u := semigroup P X n ψ with hu
    have hum : Measurable u := sg_meas M P B X hX ψ hψ hb n
    have hsplit : ∀ z, semigroup P X ((n + 1 : ℕ) : ℝ≥0) ψ z = semigroup P X 1 u z := by
      intro z
      rw [show ((n + 1 : ℕ) : ℝ≥0) = 1 + (n : ℝ≥0) by push_cast; ring]
      exact sg_add M P B X hX ψ hψ hb z 1 n
    rw [hsplit, hsplit]
    have habn : 0 < ab ^ n := pow_pos hab n
    obtain ⟨w, hw⟩ : ∃ w : E d → ℝ, w = fun z => (ab ^ n)⁻¹ * u z := ⟨_, rfl⟩
    have hwm : Measurable w := by rw [hw]; exact measurable_const.mul hum
    have hwd : ∀ x y, |w x - w y| ≤ 2 + β * V x + β * V y := by
      intro x y
      have := ih ψ hψ hb x y
      rw [hw]; dsimp only
      rw [← mul_sub, abs_mul, abs_inv, abs_of_pos habn, inv_mul_le_iff₀ habn]; exact this
    have hcon := hH w hwm hwd x y
    have hSu : ∀ z, semigroup P X 1 u z = ab ^ n * semigroup P X 1 w z := by
      intro z; rw [← sg_smul]; congr 1; funext v; rw [hw]; dsimp only; field_simp
    rw [hSu x, hSu y, ← mul_sub, abs_mul, abs_of_pos habn, pow_succ]
    calc ab ^ n * |semigroup P X 1 w x - semigroup P X 1 w y|
        ≤ ab ^ n * (ab * (2 + β * V x + β * V y)) := mul_le_mul_of_nonneg_left hcon habn.le
      _ = ab ^ n * ab * (2 + β * V x + β * V y) := by ring

theorem exp_ergodicity_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      IsInvariant P X μ → ∀ (h : E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (x : E d) (t : ℝ≥0), |semigroup P X t h x - ∫ y, h y ∂μ| ≤
        C * K * (1 + ‖x‖ ^ 2) * Real.exp (-(c * t)) := by
  have hP : IsProbabilityMeasure P := hX.1
  obtain ⟨V, hV, a, A, Bc, Cg, c₁, ha, hc₁, hbd, -, hmom⟩ := lemma_A_1_moments M P B X hX
  obtain ⟨k₁, hk₁, -, hEV, hμV⟩ := hmom 1 le_rfl
  have hV0 : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hbd y).1
  have hVm : Measurable V := hV.continuous.measurable
  -- the one-step kernel
  set κ : E d → Measure (E d) := fun y => P.map (X y 1) with hκ
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  haveI : ∀ y, IsProbabilityMeasure (κ y) := fun y =>
    Measure.isProbabilityMeasure_map (hXm y 1).aemeasurable
  have hκint : ∀ (y : E d) (φ : E d → ℝ), Measurable φ →
      ∫ z, φ z ∂κ y = semigroup P X 1 φ y := fun y φ hφ => by
    rw [hκ, integral_map (hXm y 1).aemeasurable hφ.aestronglyMeasurable]; rfl
  set γ := Real.exp (-c₁) with hγ
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hγ1 : γ < 1 := by rw [hγ]; exact Real.exp_lt_one_iff.2 (by linarith)
  set KL := k₁ / c₁ + 1 with hKL
  have hKL0 : 0 < KL := by positivity
  have hVint : ∀ y, Integrable V (κ y) := by
    intro y
    have := (hEV y 1).1
    simp only [pow_one] at this
    rw [hκ, integrable_map_measure hVm.aestronglyMeasurable (hXm y 1).aemeasurable]
    exact this
  have hlyap : ∀ y, ∫ z, V z ∂κ y ≤ γ * V y + KL := by
    intro y
    rw [hκint y V hVm]
    have h2 := (hEV y 1).2
    simp only [pow_one, NNReal.coe_one, mul_one] at h2
    have h3 : k₁ / c₁ * (1 - Real.exp (-c₁)) ≤ k₁ / c₁ :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-c₁)])
    unfold semigroup; rw [hγ, hKL]; linarith
  set R := 2 * KL / (1 - γ) + 1 with hR
  have hR' : 2 * KL / (1 - γ) < R := by linarith
  have hR0 : 0 < R := by have : 0 < 1 - γ := by linarith
                         positivity
  obtain ⟨α, hα0, hα1, ν, hν, hmin⟩ := minorization M P B X hX 1 one_pos (Real.sqrt (R / a))
  have hmin' : ∀ y, V y ≤ R → ENNReal.ofReal α • ν ≤ κ y := by
    intro y hy
    apply hmin
    have h1 : ‖y‖ ^ 2 ≤ R / a := by rw [le_div_iff₀ ha]; linarith [(hbd y).1]
    have := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  obtain ⟨ab0, β, hβ, hab0, hab1, hH⟩ := harris_contraction κ V hVm hV0 γ KL hγ0 hγ1 hKL0
    hVint hlyap α R hα0 hα1 hR' ν hmin'
  set ab := max ab0 (1 / 2) with hab
  have habpos : 0 < ab := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hab1' : ab < 1 := max_lt hab1 (by norm_num)
  have hH' : ∀ φ : E d → ℝ, Measurable φ → (∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) →
      ∀ x y, |semigroup P X 1 φ x - semigroup P X 1 φ y| ≤ ab * (2 + β * V x + β * V y) := by
    intro φ hφ hd x y
    rw [← hκint x φ hφ, ← hκint y φ hφ]
    refine (hH φ hφ hd x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have := hV0 x; have := hV0 y; positivity
  have hiter := iterate_bound M P B X hX V ab β habpos hβ hV0 hH'
  -- constants
  set c := -Real.log ab with hc
  have hc0 : 0 < c := by rw [hc]; exact neg_pos.2 (Real.log_neg habpos hab1')
  set MV := k₁ / c₁ with hMV
  set C₀ := 2 + β * (|A| + |Bc|) + β * MV with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ * Real.exp c, c, by positivity, hc0, fun μ hμp hμ h hh K hK x t => ?_⟩
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  -- μ(V) ≤ MV
  have hμVi : Integrable V μ := by
    have hl := (hμV μ hμp hμ).1
    simp only [pow_one] at hl
    refine ⟨hVm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hV0)]
    exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  have hμVb : ∫ y, V y ∂μ ≤ MV := by
    have hl := (hμV μ hμp hμ).1
    simp only [pow_one] at hl
    rw [← ofReal_integral_eq_lintegral_ofReal hμVi (Eventually.of_forall hV0)] at hl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hl
  -- reduce to `|φ| ≤ 1`
  rcases hK0.lt_or_eq with hKpos | hKz
  swap
  · have h0 : h = fun _ => 0 := by
      funext y; have := hK y; rw [← hKz] at this; exact abs_nonpos_iff.1 this
    subst h0
    rw [← hKz]; simp [semigroup]
  set φ : E d → ℝ := fun y => K⁻¹ * h y with hφ
  have hφm : Measurable φ := measurable_const.mul hh
  have hφb : ∀ y, |φ y| ≤ 1 := fun y => by
    simp only [hφ, abs_mul, abs_inv, abs_of_pos hKpos]
    rw [inv_mul_le_iff₀ hKpos, mul_one]; exact hK y
  have hhφ : h = fun y => K * φ y := by funext y; simp only [hφ]; field_simp
  -- main estimate for φ
  set n := ⌊(t : ℝ)⌋₊ with hn
  set r : ℝ≥0 := t - n with hr
  have htn : (n : ℝ≥0) + r = t := by
    rw [hr]; refine add_tsub_cancel_of_le ?_
    have : (n : ℝ) ≤ t := Nat.floor_le t.2
    exact_mod_cast this
  set ψ := semigroup P X r φ with hψ
  have hψm : Measurable ψ := sg_meas M P B X hX φ hφm hφb r
  have hψb : ∀ y, |ψ y| ≤ 1 := sg_bound P X φ hφb r
  have hSt : ∀ y, semigroup P X t φ y = semigroup P X n ψ y := by
    intro y; rw [← htn]; exact sg_add M P B X hX φ hφm hφb y n r
  have hpair : ∀ y, |semigroup P X t φ x - semigroup P X t φ y| ≤
      ab ^ n * (2 + β * V x + β * V y) := fun y => by
    rw [hSt, hSt]; exact hiter n ψ hψm hψb x y
  have hStm : Measurable (semigroup P X t φ) := sg_meas M P B X hX φ hφm hφb t
  have hStb := sg_bound P X φ hφb t
  have hSti : Integrable (semigroup P X t φ) μ := Integrable.of_bound hStm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hStb y)
  have hinv := inv_integral M P B X hX μ hμ φ hφm hφb t
  have hmain : |semigroup P X t φ x - ∫ y, φ y ∂μ| ≤
      ab ^ n * (2 + β * V x + β * MV) := by
    rw [← hinv]
    have e1 : semigroup P X t φ x - ∫ y, semigroup P X t φ y ∂μ =
        ∫ y, (semigroup P X t φ x - semigroup P X t φ y) ∂μ := by
      rw [integral_sub (integrable_const _) hSti, integral_const]; simp
    rw [e1]
    have hab_n : 0 ≤ ab ^ n := (pow_pos habpos n).le
    calc |∫ y, (semigroup P X t φ x - semigroup P X t φ y) ∂μ|
        = ‖∫ y, (semigroup P X t φ x - semigroup P X t φ y) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖semigroup P X t φ x - semigroup P X t φ y‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, ab ^ n * (2 + β * V x + β * V y) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (Eventually.of_forall fun y => ?_)
          · refine ((integrable_const (ab ^ n * (2 + β * V x))).add
              ((hμVi.const_mul β).const_mul (ab ^ n))).congr (Eventually.of_forall fun y => ?_)
            simp only [Pi.add_apply]; ring
          · dsimp only; rw [Real.norm_eq_abs]; exact hpair y
      _ = ab ^ n * (2 + β * V x + β * ∫ y, V y ∂μ) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hμVi.const_mul β),
            integral_const_mul, integral_const]; simp
      _ ≤ ab ^ n * (2 + β * V x + β * MV) := by gcongr
  -- convert to the stated bound
  have hVx : V x ≤ (|A| + |Bc|) * (1 + ‖x‖ ^ 2) := by
    have := (hbd x).2
    have h2 : A * ‖x‖ ^ 2 ≤ |A| * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    nlinarith [le_abs_self Bc, abs_nonneg A, abs_nonneg Bc, sq_nonneg ‖x‖]
  have hbr : 2 + β * V x + β * MV ≤ C₀ * (1 + ‖x‖ ^ 2) := by
    have h1 : β * V x ≤ β * ((|A| + |Bc|) * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left hVx hβ.le
    have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
    have hMV0 : 0 ≤ MV := by positivity
    rw [hC₀def]; nlinarith [mul_nonneg hβ.le hMV0, mul_nonneg (mul_nonneg hβ.le hMV0) hx2]
  have habn : ab ^ n ≤ Real.exp c * Real.exp (-(c * t)) := by
    rw [← Real.exp_add]
    have hlog : ab ^ n = Real.exp (-(c * n)) := by
      rw [hc, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log habpos]
    rw [hlog]
    apply Real.exp_le_exp.2
    have : (t : ℝ) < n + 1 := Nat.lt_floor_add_one _
    nlinarith
  rw [hhφ, sg_smul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hKpos]
  calc K * |semigroup P X t φ x - ∫ y, φ y ∂μ|
      ≤ K * (ab ^ n * (2 + β * V x + β * MV)) := mul_le_mul_of_nonneg_left hmain hK0
    _ ≤ K * ((Real.exp c * Real.exp (-(c * t))) * (C₀ * (1 + ‖x‖ ^ 2))) := by
        gcongr
        have := hV0 x
        have : 0 ≤ MV := by positivity
        positivity
    _ = C₀ * Real.exp c * K * (1 + ‖x‖ ^ 2) * Real.exp (-(c * t)) := by ring

end GPhNGIDiffusion.OccupationCLT.EE

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : Measure (GPhNGIDiffusion.OccupationCLT.E d),
      IsProbabilityMeasure μ → GPhNGIDiffusion.OccupationCLT.IsInvariant P X μ →
      ∀ (h : GPhNGIDiffusion.OccupationCLT.E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (x : GPhNGIDiffusion.OccupationCLT.E d) (t : ℝ≥0),
        |GPhNGIDiffusion.OccupationCLT.semigroup P X t h x - ∫ y, h y ∂μ| ≤
          C * K * (1 + ‖x‖ ^ 2) * Real.exp (-(c * t)) :=
  GPhNGIDiffusion.OccupationCLT.EE.exp_ergodicity_proof M P B X hX
